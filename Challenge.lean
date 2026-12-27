/-
  Challenge.lean — Track A (`formal_pebbling_and_tseitin_h1`)
  Palomar v0.4 Choice-Free Pure-`Init` Lean v4.36.0 Specification:
    1. Bennett–Li–Vitányi Reversible Pebbling Space-Capacity Laws (`v < 2^S` dirty, `2*n ≤ 2^S` clean),
       Adjoint Roundtrip Uncomputation, and Knuth–Levine 25-Step (`< 3^3 = 27`) Schedule on `S = 4, N = 8`.
    2. Simplicial `H^1(G, F_2) ≠ 0` Cohomological Parity Lower Bounds for Arbitrary XOR-CSPs,
       Universal Odd-Charge Tseitin Graph Unsatisfiability, and Mermin–Peres `3 x 3` Magic-Square
       Quantum Contextuality vs. `6/6` Proper 5-Context `H^0` Presheaf Gluing.
-/
module

@[expose] public section

namespace PebblingAndTseitinH1

-- ============================================================================
-- PART I: Choice-Free Reversible Pebbling Machine on Linear Dependency Chains
-- ============================================================================

inductive PebbleOp where
  | compute (node : Nat)
  | uncompute (node : Nat)
  deriving DecidableEq, Repr

def PebbleOp.adjoint : PebbleOp → PebbleOp
  | .compute v => .uncompute v
  | .uncompute v => .compute v

def adjointTrace (ops : List PebbleOp) : List PebbleOp :=
  (ops.reverse).map PebbleOp.adjoint

def memNat (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (x == v) || memNat v xs

def eraseNode (v : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match x == v with
    | true => eraseNode v xs
    | false => x :: eraseNode v xs

/-- `Nat.sub`-free parent residency predicate on `1 -> 2 -> ...`:
    `0` is invalid, `1` reads the always-available input `0`, and `k + 2` requires `k + 1` in `live`. -/
def linearParentLive (live : List Nat) : Nat → Bool
  | 0 => false
  | 1 => true
  | k + 2 => memNat (k + 1) live

def linearComputeGuard (sCap : Nat) (live : List Nat) (v : Nat) : Bool :=
  decide (1 ≤ v) && linearParentLive live v && (!(memNat v live))
    && decide ((v :: live).length ≤ sCap)

def linearUncomputeGuard (sCap : Nat) (live : List Nat) (v : Nat) : Bool :=
  decide (1 ≤ v) && linearParentLive live v && memNat v live
    && decide (live.length ≤ sCap)

def stepLinear (sCap : Nat) (live : List Nat) (op : PebbleOp) : Option (List Nat) :=
  match op with
  | .compute v =>
    match linearComputeGuard sCap live v with
    | true => some (v :: live)
    | false => none
  | .uncompute v =>
    match linearUncomputeGuard sCap live v with
    | true => some (eraseNode v live)
    | false => none

def replayLinear (sCap : Nat) (live : List Nat) : List PebbleOp → Option (List Nat)
  | [] =>
    match decide (live.length ≤ sCap) with
    | true => some live
    | false => none
  | op :: ops =>
    match stepLinear sCap live op with
    | none => none
    | some live' => replayLinear sCap live' ops

/-- Optimal dirty-target schedules reaching `2^S - 1` (`1, 3, 7, 15`) for `S = 1, 2, 3, 4`. -/
def dirtyScheduleS1 : List PebbleOp :=
  [.compute 1]

def dirtyScheduleS2 : List PebbleOp :=
  [.compute 1, .compute 2, .uncompute 1, .compute 3]

def dirtyScheduleS3 : List PebbleOp :=
  [ .compute 1, .compute 2, .uncompute 1, .compute 3, .compute 4, .uncompute 3,
    .compute 1, .uncompute 2, .uncompute 1,
    .compute 5, .compute 6, .uncompute 5, .compute 7 ]

def dirtyScheduleS4 : List PebbleOp :=
  [ .compute 1, .compute 2, .compute 3, .compute 4, .uncompute 3, .uncompute 2, .uncompute 1,
    .compute 5, .compute 6, .uncompute 5, .compute 7, .compute 8, .uncompute 7,
    .compute 5, .uncompute 6, .compute 1, .uncompute 5, .compute 2, .uncompute 1,
    .compute 3, .uncompute 4, .compute 1, .uncompute 3, .uncompute 2, .uncompute 1,
    .compute 9, .compute 10, .uncompute 9, .compute 11, .compute 12, .uncompute 11,
    .compute 9, .uncompute 10, .uncompute 9,
    .compute 13, .compute 14, .uncompute 13, .compute 15 ]

/-- Optimal clean-target schedules reaching `[2^(S-1)]` (`[1], [2], [4], [8]`) for `S = 1..4`,
    including the 25-step Knuth–Levine schedule beating naive `3^3 = 27` at `S = 4, N = 8`. -/
def cleanScheduleS1 : List PebbleOp :=
  [.compute 1]

def cleanScheduleS2 : List PebbleOp :=
  [.compute 1, .compute 2, .uncompute 1]

def cleanScheduleS3 : List PebbleOp :=
  [ .compute 1, .compute 2, .uncompute 1,
    .compute 3, .compute 4, .uncompute 3,
    .compute 1, .uncompute 2, .uncompute 1 ]

def knuthLevineCleanS4N8 : List PebbleOp :=
  [ .compute 1, .compute 2, .compute 3, .compute 4, .uncompute 3, .uncompute 2, .uncompute 1,
    .compute 5, .compute 6, .uncompute 5, .compute 7, .compute 8, .uncompute 7,
    .compute 5, .uncompute 6, .compute 1, .uncompute 5, .compute 2, .uncompute 1,
    .compute 3, .uncompute 4, .compute 1, .uncompute 3, .uncompute 2, .uncompute 1 ]

-- ============================================================================
-- PART II: Simplicial `H^1(G, F_2) ≠ 0` Cohomological Parity & Contextuality
-- ============================================================================

/-- Folded `F_2` parity sum `f 0 ⊕ f 1 ⊕ ... ⊕ f (n - 1)` with zero `Nat.sub`. -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

/-- Universal `all` check over indices `0 .. n - 1` with zero `Nat.sub`. -/
def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allRange n f && f n

/-- Finite `F_2` linear / XOR constraint presheaf over `numVars` variables and `numClauses` contexts. -/
structure XorConstraintSystem where
  numVars : Nat
  numClauses : Nat
  incidence : Nat → Nat → Bool
  rhs : Nat → Bool

def evalClauseParity (sys : XorConstraintSystem) (assign : Nat → Bool) (c : Nat) : Bool :=
  xorRange sys.numVars (fun v => sys.incidence c v && assign v)

def satisfiesXorSystem (sys : XorConstraintSystem) (assign : Nat → Bool) : Bool :=
  allRange sys.numClauses (fun c => evalClauseParity sys assign c == sys.rhs c)

/-- Simplicial `H^1` dual cocycle witness `y : Nat → Bool`:
    1. Every variable `v < numVars` has even weighted degree across `y`-selected clauses (`∂* y = 0`),
    2. The `y`-selected right-hand-side parity is odd (`⟨y, rhs⟩ = 1 ≠ 0` in `H^1`). -/
def isCohomologicalH1Witness (sys : XorConstraintSystem) (y : Nat → Bool) : Bool :=
  allRange sys.numVars (fun v => !(xorRange sys.numClauses (fun c => y c && sys.incidence c v)))
    && xorRange sys.numClauses (fun c => y c && sys.rhs c)

/-- System obtained by dropping a single context `dropIdx` (testing `H^0` gluing on proper sub-covers). -/
def dropSingleClause (sys : XorConstraintSystem) (dropIdx : Nat) : XorConstraintSystem where
  numVars := sys.numVars
  numClauses := sys.numClauses
  incidence := fun c v => if c == dropIdx then false else sys.incidence c v
  rhs := fun c => if c == dropIdx then false else sys.rhs c

/-- Undirected finite graph on `numVerts` vertices with indexed edge list `edges : Nat → (Nat × Nat)`. -/
structure IndexedGraph where
  numVerts : Nat
  numEdges : Nat
  endpointA : Nat → Nat
  endpointB : Nat → Nat

def graphEndpointsInRange (G : IndexedGraph) : Bool :=
  allRange G.numEdges (fun e =>
    decide (G.endpointA e < G.numVerts) && decide (G.endpointB e < G.numVerts))

/-- Edge-vertex incidence over `F_2` (`xor` handles self-loops cleanly: `u == v` contributes `0 mod 2`). -/
def tseitinXorSystem (G : IndexedGraph) (charge : Nat → Bool) : XorConstraintSystem where
  numVars := G.numEdges
  numClauses := G.numVerts
  incidence := fun v e => xor (G.endpointA e == v) (G.endpointB e == v)
  rhs := charge

def triangleGraphK3 : IndexedGraph where
  numVerts := 3
  numEdges := 3
  endpointA := fun e => if e == 0 then 0 else if e == 1 then 1 else 2
  endpointB := fun e => if e == 0 then 1 else if e == 1 then 2 else 0

def oddTriangleCharge : Nat → Bool :=
  fun v => v == 0

def evenTriangleCharge : Nat → Bool :=
  fun v => (v == 0) || (v == 1)

/-- Mermin–Peres `3 x 3` magic-square quantum contextuality system:
    9 observables `0..8` arranged in a `3 x 3` grid (`row r` = `{3r, 3r+1, 3r+2}`,
    `col k` = `{k, k+3, k+6}`). Contexts `0, 1, 2` are the 3 rows (parity `false = +1`);
    contexts `3, 4, 5` are the 3 columns (parities `false, false, true`, encoding `-I` on column 2). -/
def merminPeresIncidence (c v : Nat) : Bool :=
  if c == 0 then (v == 0) || (v == 1) || (v == 2)
  else if c == 1 then (v == 3) || (v == 4) || (v == 5)
  else if c == 2 then (v == 6) || (v == 7) || (v == 8)
  else if c == 3 then (v == 0) || (v == 3) || (v == 6)
  else if c == 4 then (v == 1) || (v == 4) || (v == 7)
  else if c == 5 then (v == 2) || (v == 5) || (v == 8)
  else false

def merminPeresSystem : XorConstraintSystem where
  numVars := 9
  numClauses := 6
  incidence := merminPeresIncidence
  rhs := fun c => c == 5

def allClausesWitness (_c : Nat) : Bool := true

-- ============================================================================
-- PART III: Twelve Public Theorems (`Challenge.lean` <-> `Solution.lean`)
-- ============================================================================

/-- Theorem 1 (Universal All-`S` Dirty Reversible Pebbling Capacity Barrier):
    No schedule starting from `[]` with pebble cap `sCap` can ever place a pebble on `v ≥ 2 ^ sCap`. -/
theorem bennett_li_vitanyi_dirty_capacity_upper_bound
    (sCap : Nat) (ops : List PebbleOp) (finalLive : List Nat) (v : Nat)
    (hReplay : replayLinear sCap [] ops = some finalLive)
    (hMem : memNat v finalLive = true) :
    v < 2 ^ sCap := by
  sorry

/-- Theorem 2 (Universal All-`S` Clean Reversible Pebbling Capacity Barrier):
    No schedule starting from `[]` with pebble cap `sCap` can leave a clean singleton `[n]`
    with `2 * n > 2 ^ sCap` (i.e. `n ≤ 2^(sCap - 1)` for `sCap ≥ 1`, and impossible for `sCap = 0`). -/
theorem bennett_clean_singleton_capacity_upper_bound
    (sCap : Nat) (ops : List PebbleOp) (n : Nat)
    (hReplay : replayLinear sCap [] ops = some [n]) :
    2 * n ≤ 2 ^ sCap := by
  sorry

/-- Theorem 3 (Sharpness of `2^S - 1` Dirty Capacity Across `S = 1, 2, 3, 4`):
    Explicit schedules reach nodes `1, 3, 7, 15` under `S = 1, 2, 3, 4`, while `2, 4, 8, 16`
    are universally unreachable across all schedules of any length. -/
theorem dirty_capacity_sharp_S1_S2_S3_S4 :
    (∃ L, replayLinear 1 [] dirtyScheduleS1 = some L ∧ memNat 1 L = true) ∧
    (∃ L, replayLinear 2 [] dirtyScheduleS2 = some L ∧ memNat 3 L = true) ∧
    (∃ L, replayLinear 3 [] dirtyScheduleS3 = some L ∧ memNat 7 L = true) ∧
    (∃ L, replayLinear 4 [] dirtyScheduleS4 = some L ∧ memNat 15 L = true) ∧
    (∀ ops L, replayLinear 3 [] ops = some L → memNat 8 L = false) ∧
    (∀ ops L, replayLinear 4 [] ops = some L → memNat 16 L = false) := by
  sorry

/-- Theorem 4 (Sharpness of `2^(S-1)` Clean Capacity & Knuth–Levine 25-Step `< 3^3 = 27` Schedule):
    Explicit schedules cleanly compute `[1]` (`1` step), `[2]` (`3` steps), `[4]` (`9` steps),
    and `[8]` (`25 < 27` steps at `S = 4`), while `[9]` is universally unreachable cleanly at `S = 4`. -/
theorem clean_capacity_sharp_and_knuth_levine_25_beats_27 :
    replayLinear 1 [] cleanScheduleS1 = some [1] ∧
    replayLinear 2 [] cleanScheduleS2 = some [2] ∧
    replayLinear 3 [] cleanScheduleS3 = some [4] ∧
    replayLinear 4 [] knuthLevineCleanS4N8 = some [8] ∧
    knuthLevineCleanS4N8.length = 25 ∧
    25 < 3 ^ 3 ∧
    (∀ ops, replayLinear 4 [] ops ≠ some [9]) := by
  sorry

/-- Theorem 5 (Universal Reversible Uncomputation Roundtrip):
    Every valid schedule `ops` starting from `[]` under pebble budget `sCap` is inverted cleanly
    back to `some []` (`0` residual dirty pebbles) when followed by `adjointTrace ops`. -/
theorem reversible_trace_adjoint_roundtrip_to_empty
    (sCap : Nat) (ops : List PebbleOp) (mid : List Nat)
    (hFwd : replayLinear sCap [] ops = some mid) :
    replayLinear sCap [] (ops ++ adjointTrace ops) = some [] := by
  sorry

/-- Theorem 6 (Universal Simplicial `H^1(G, F_2) ≠ 0` Cohomological Parity Obstruction):
    If `isCohomologicalH1Witness sys y = true`, no assignment `assign` satisfies `sys`. -/
theorem cohomological_h1_parity_obstruction_unsat
    (sys : XorConstraintSystem) (y : Nat → Bool)
    (hWit : isCohomologicalH1Witness sys y = true) :
    ∀ assign : Nat → Bool, satisfiesXorSystem sys assign = false := by
  sorry

/-- Theorem 7 (Universal Odd-Charge Tseitin Graph Unsatisfiability Theorem):
    For every finite graph `G` with valid endpoints `< G.numVerts` and odd total charge
    `xorRange G.numVerts charge = true`, the Tseitin parity system has no satisfying assignment. -/
theorem tseitin_odd_charge_graph_unsat_for_all_graphs
    (G : IndexedGraph) (charge : Nat → Bool)
    (hValid : graphEndpointsInRange G = true)
    (hOdd : xorRange G.numVerts charge = true) :
    ∀ edgeAssign : Nat → Bool, satisfiesXorSystem (tseitinXorSystem G charge) edgeAssign = false := by
  sorry

/-- Theorem 8 (Minimal Unsatisfiable Core on Odd-Charge `K_3`):
    Odd-charge `K_3` is globally unsatisfiable (`H^1 ≠ 0`), whereas dropping any single vertex
    constraint `v ∈ {0, 1, 2}` admits an explicit global `H^0` edge assignment (`3/3` proper sub-covers glue). -/
theorem tseitin_triangle_minimal_unsat_and_single_vertex_gluing :
    (∀ a, satisfiesXorSystem (tseitinXorSystem triangleGraphK3 oddTriangleCharge) a = false) ∧
    (∃ a0, satisfiesXorSystem (dropSingleClause (tseitinXorSystem triangleGraphK3 oddTriangleCharge) 0) a0 = true) ∧
    (∃ a1, satisfiesXorSystem (dropSingleClause (tseitinXorSystem triangleGraphK3 oddTriangleCharge) 1) a1 = true) ∧
    (∃ a2, satisfiesXorSystem (dropSingleClause (tseitinXorSystem triangleGraphK3 oddTriangleCharge) 2) a2 = true) := by
  sorry

/-- Theorem 9 (Mermin–Peres `3 x 3` Magic-Square Quantum Contextuality Obstruction):
    No non-contextual `0/1` assignment `assign : Nat → Bool` satisfies all 6 row/column parity contexts. -/
theorem mermin_peres_magic_square_contextuality_h1_obstruction :
    isCohomologicalH1Witness merminPeresSystem allClausesWitness = true ∧
    (∀ assign : Nat → Bool, satisfiesXorSystem merminPeresSystem assign = false) := by
  sorry

/-- Theorem 10 (Presheaf Local-Consistency vs. Global `H^1` Non-Gluing on Mermin–Peres):
    Removing any single context `c ∈ {0, 1, 2, 3, 4, 5}` from the Mermin–Peres magic square
    restores global `H^0` satisfiability (`6/6` maximal proper 5-context sub-presheaves glue!). -/
theorem mermin_peres_all_six_five_context_subpresheaves_glue :
    (∃ a0, satisfiesXorSystem (dropSingleClause merminPeresSystem 0) a0 = true) ∧
    (∃ a1, satisfiesXorSystem (dropSingleClause merminPeresSystem 1) a1 = true) ∧
    (∃ a2, satisfiesXorSystem (dropSingleClause merminPeresSystem 2) a2 = true) ∧
    (∃ a3, satisfiesXorSystem (dropSingleClause merminPeresSystem 3) a3 = true) ∧
    (∃ a4, satisfiesXorSystem (dropSingleClause merminPeresSystem 4) a4 = true) ∧
    (∃ a5, satisfiesXorSystem (dropSingleClause merminPeresSystem 5) a5 = true) := by
  sorry

/-- Theorem 11 (Negative Boundary Falsifier — `S = 3` Cannot Cleanly Reach Node `5`):
    Refutes over-claimed clean capacity `5 > 2^(3-1) = 4` across all schedules of arbitrary length. -/
theorem mutant_overclaimed_s3_reaches_clean_5_rejected :
    ∀ ops : List PebbleOp, replayLinear 3 [] ops ≠ some [5] := by
  sorry

/-- Theorem 12 (Negative Boundary Falsifier — Even-Charge Tseitin Admits Global `H^0` Section):
    Flipping total charge parity on `K_3` from odd to even kills the `H^1` obstruction and admits
    an explicit satisfying assignment. -/
theorem mutant_even_charge_tseitin_false_obstruction_rejected :
    xorRange triangleGraphK3.numVerts evenTriangleCharge = false ∧
    (∃ edgeAssign : Nat → Bool,
      satisfiesXorSystem (tseitinXorSystem triangleGraphK3 evenTriangleCharge) edgeAssign = true) := by
  sorry

end PebblingAndTseitinH1
