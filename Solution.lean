/-
  Solution.lean — Track A (`formal_pebbling_and_tseitin_h1`)
  Palomar v0.4 Choice-Free Pure-`Init` Lean v4.36.0 Complete Proofs:
    - Zero `sorry`, zero `admit`, zero `Classical.choice`, zero `native_decide`, zero `Mathlib`, zero `Nat.sub`.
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

def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allRange n f && f n

structure XorConstraintSystem where
  numVars : Nat
  numClauses : Nat
  incidence : Nat → Nat → Bool
  rhs : Nat → Bool

def evalClauseParity (sys : XorConstraintSystem) (assign : Nat → Bool) (c : Nat) : Bool :=
  xorRange sys.numVars (fun v => sys.incidence c v && assign v)

def satisfiesXorSystem (sys : XorConstraintSystem) (assign : Nat → Bool) : Bool :=
  allRange sys.numClauses (fun c => evalClauseParity sys assign c == sys.rhs c)

def isCohomologicalH1Witness (sys : XorConstraintSystem) (y : Nat → Bool) : Bool :=
  allRange sys.numVars (fun v => !(xorRange sys.numClauses (fun c => y c && sys.incidence c v)))
    && xorRange sys.numClauses (fun c => y c && sys.rhs c)

def dropSingleClause (sys : XorConstraintSystem) (dropIdx : Nat) : XorConstraintSystem where
  numVars := sys.numVars
  numClauses := sys.numClauses
  incidence := fun c v => if c == dropIdx then false else sys.incidence c v
  rhs := fun c => if c == dropIdx then false else sys.rhs c

structure IndexedGraph where
  numVerts : Nat
  numEdges : Nat
  endpointA : Nat → Nat
  endpointB : Nat → Nat

def graphEndpointsInRange (G : IndexedGraph) : Bool :=
  allRange G.numEdges (fun e =>
    decide (G.endpointA e < G.numVerts) && decide (G.endpointB e < G.numVerts))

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
-- PRIVATE ENGINE A: Structural `memNat`, `nodupBool`, `SameSet` & Adjoint Roundtrip
-- ============================================================================

private theorem beq_nat_eq_false_iff (a b : Nat) : (a == b) = false ↔ a ≠ b := by
  constructor
  · intro h hEq
    subst hEq
    rw [beq_self_eq_true a] at h
    cases h
  · intro hNe
    cases hB : (a == b) with
    | false => rfl
    | true => exact False.elim (hNe (eq_of_beq hB))

private theorem memNat_cons_self (v : Nat) (L : List Nat) :
    memNat v (v :: L) = true := by
  unfold memNat
  rw [beq_self_eq_true v]
  rfl

private theorem memNat_cons_of_ne {u v : Nat} (hNe : u ≠ v) (L : List Nat) :
    memNat u (v :: L) = memNat u L := by
  have hFalse : (v == u) = false := (beq_nat_eq_false_iff v u).mpr (fun h => hNe h.symm)
  change ((v == u) || memNat u L) = memNat u L
  rw [hFalse, Bool.false_or]

private theorem memNat_eraseNode_self (v : Nat) (L : List Nat) :
    memNat v (eraseNode v L) = false := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold eraseNode
    cases hxv : (x == v) with
    | true => exact ih
    | false =>
      unfold memNat
      rw [hxv]
      exact ih

private theorem memNat_eraseNode_of_ne {u v : Nat} (hNe : u ≠ v) (L : List Nat) :
    memNat u (eraseNode v L) = memNat u L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold eraseNode
    cases hxv : (x == v) with
    | true =>
      have hEq : x = v := eq_of_beq hxv
      subst hEq
      rw [memNat_cons_of_ne hNe xs]
      exact ih
    | false =>
      unfold memNat
      rw [ih]

private def nodupBool : List Nat → Bool
  | [] => true
  | x :: xs => (!(memNat x xs)) && nodupBool xs

private theorem nodupBool_eraseNode (v : Nat) (L : List Nat)
    (hNd : nodupBool L = true) :
    nodupBool (eraseNode v L) = true := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold nodupBool at hNd
    have h1 := ((Bool.and_eq_true _ _).mp hNd).1
    have h2 := ((Bool.and_eq_true _ _).mp hNd).2
    have hAbs : memNat x xs = false := by
      cases hm : memNat x xs with
      | false => rfl
      | true => rw [hm] at h1; cases h1
    unfold eraseNode
    cases hxv : (x == v) with
    | true => exact ih h2
    | false =>
      have hNe : x ≠ v := (beq_nat_eq_false_iff x v).mp hxv
      unfold nodupBool
      rw [memNat_eraseNode_of_ne hNe xs, hAbs, ih h2]
      rfl

private theorem eraseNode_length_le (v : Nat) (L : List Nat) :
    (eraseNode v L).length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold eraseNode
    cases (x == v) with
    | true => exact Nat.le_trans ih (Nat.le_succ xs.length)
    | false => exact Nat.succ_le_succ ih

private theorem eraseNode_length_lt_of_mem (v : Nat) (L : List Nat)
    (hMem : memNat v L = true) :
    (eraseNode v L).length < L.length := by
  induction L with
  | nil => cases hMem
  | cons x xs ih =>
    unfold memNat at hMem
    unfold eraseNode
    cases hxv : (x == v) with
    | true =>
      exact Nat.lt_of_le_of_lt (eraseNode_length_le v xs) (Nat.lt_succ_self xs.length)
    | false =>
      rw [hxv] at hMem
      have hSub : memNat v xs = true := hMem
      exact Nat.succ_lt_succ (ih hSub)

private theorem eraseNode_of_mem_false (v : Nat) (L : List Nat)
    (hAbs : memNat v L = false) :
    eraseNode v L = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold memNat at hAbs
    cases hxv : (x == v) with
    | true => rw [hxv] at hAbs; cases hAbs
    | false =>
      rw [hxv] at hAbs
      have hSub : memNat v xs = false := hAbs
      unfold eraseNode
      rw [hxv, ih hSub]

private theorem eraseNode_length_add_one_of_nodup (v : Nat) (L : List Nat)
    (hNd : nodupBool L = true) (hMem : memNat v L = true) :
    (eraseNode v L).length + 1 = L.length := by
  induction L with
  | nil => cases hMem
  | cons x xs ih =>
    unfold nodupBool at hNd
    have h1 := ((Bool.and_eq_true _ _).mp hNd).1
    have h2 := ((Bool.and_eq_true _ _).mp hNd).2
    have hAbs : memNat x xs = false := by
      cases hm : memNat x xs with
      | false => rfl
      | true => rw [hm] at h1; cases h1
    unfold memNat at hMem
    unfold eraseNode
    cases hxv : (x == v) with
    | true =>
      have hEq : x = v := eq_of_beq hxv
      subst hEq
      rw [eraseNode_of_mem_false x xs hAbs]
      rfl
    | false =>
      rw [hxv] at hMem
      have hSub : memNat v xs = true := hMem
      simp only [List.length_cons]
      exact congrArg (· + 1) (ih h2 hSub)

private def SameSet (L₁ L₂ : List Nat) : Prop :=
  ∀ u : Nat, memNat u L₁ = memNat u L₂

private theorem sameSet_refl (L : List Nat) : SameSet L L :=
  fun _ => rfl

private theorem sameSet_eq_nil {L : List Nat} (h : SameSet L []) : L = [] := by
  cases L with
  | nil => rfl
  | cons x xs =>
    have hx := h x
    rw [memNat_cons_self x xs] at hx
    cases hx

private theorem nodup_subset_length_le (L₁ : List Nat) :
    ∀ (L₂ : List Nat), nodupBool L₁ = true →
      (∀ u, memNat u L₁ = true → memNat u L₂ = true) →
      L₁.length ≤ L₂.length := by
  induction L₁ with
  | nil =>
    intro L₂ _ _
    exact Nat.zero_le L₂.length
  | cons x xs ih =>
    intro L₂ hNd hSub
    unfold nodupBool at hNd
    have h1 := ((Bool.and_eq_true _ _).mp hNd).1
    have h2 := ((Bool.and_eq_true _ _).mp hNd).2
    have hAbs : memNat x xs = false := by
      cases hm : memNat x xs with
      | false => rfl
      | true => rw [hm] at h1; cases h1
    have hxIn2 : memNat x L₂ = true := hSub x (memNat_cons_self x xs)
    have hSub' : ∀ u, memNat u xs = true → memNat u (eraseNode x L₂) = true := by
      intro u hu
      have hNe : u ≠ x := by
        intro hEq
        subst hEq
        rw [hAbs] at hu
        cases hu
      rw [memNat_eraseNode_of_ne hNe L₂]
      exact hSub u (by rw [memNat_cons_of_ne hNe xs]; exact hu)
    have hLe := ih (eraseNode x L₂) h2 hSub'
    have hLt := eraseNode_length_lt_of_mem x L₂ hxIn2
    simp only [List.length_cons]
    omega

private theorem nodup_sameSet_length_eq {L₁ L₂ : List Nat}
    (hNd1 : nodupBool L₁ = true) (hNd2 : nodupBool L₂ = true)
    (hSame : SameSet L₁ L₂) :
    L₁.length = L₂.length := by
  have h12 : L₁.length ≤ L₂.length :=
    nodup_subset_length_le L₁ L₂ hNd1 (fun u hu => (hSame u) ▸ hu)
  have h21 : L₂.length ≤ L₁.length :=
    nodup_subset_length_le L₂ L₁ hNd2 (fun u hu => (hSame u).symm ▸ hu)
  omega

private theorem linearParentLive_sameSet {L₁ L₂ : List Nat} (hSame : SameSet L₁ L₂) (v : Nat) :
    linearParentLive L₁ v = linearParentLive L₂ v := by
  cases v with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      unfold linearParentLive
      exact hSame (m + 1)

private theorem linearParentLive_cons_self (L : List Nat) (v : Nat) :
    linearParentLive (v :: L) v = linearParentLive L v := by
  cases v with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      unfold linearParentLive
      exact memNat_cons_of_ne (by omega) L

private theorem linearParentLive_erase_self (L : List Nat) (v : Nat) :
    linearParentLive (eraseNode v L) v = linearParentLive L v := by
  cases v with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      unfold linearParentLive
      exact memNat_eraseNode_of_ne (by omega) L

private theorem stepLinear_preserves_nodup_and_cap {sCap : Nat} {L L' : List Nat} {op : PebbleOp}
    (hNd : nodupBool L = true)
    (hStep : stepLinear sCap L op = some L') :
    nodupBool L' = true ∧ L'.length ≤ sCap ∧ L.length ≤ sCap := by
  cases op with
  | compute v =>
    dsimp only [stepLinear] at hStep
    cases hG : linearComputeGuard sCap L v with
    | false => rw [hG] at hStep; cases hStep
    | true =>
      rw [hG] at hStep
      injection hStep with hEq
      subst hEq
      unfold linearComputeGuard at hG
      have hA := (Bool.and_eq_true _ _).mp hG
      have hCap : (v :: L).length ≤ sCap := of_decide_eq_true hA.2
      have hB := (Bool.and_eq_true _ _).mp hA.1
      have hNotMem : (!(memNat v L)) = true := hB.2
      refine ⟨?_, hCap, by simp only [List.length_cons] at hCap; omega⟩
      unfold nodupBool
      rw [hNotMem, hNd]
      rfl
  | uncompute v =>
    dsimp only [stepLinear] at hStep
    cases hG : linearUncomputeGuard sCap L v with
    | false => rw [hG] at hStep; cases hStep
    | true =>
      rw [hG] at hStep
      injection hStep with hEq
      subst hEq
      unfold linearUncomputeGuard at hG
      have hCapL : L.length ≤ sCap := of_decide_eq_true ((Bool.and_eq_true _ _).mp hG).2
      exact ⟨nodupBool_eraseNode v L hNd, Nat.le_trans (eraseNode_length_le v L) hCapL, hCapL⟩

private theorem stepLinear_adjoint_sameSet {sCap : Nat} {L L' R' : List Nat} {op : PebbleOp}
    (hNdL : nodupBool L = true)
    (hStep : stepLinear sCap L op = some L')
    (hNdR' : nodupBool R' = true)
    (hSame : SameSet R' L') :
    ∃ R, stepLinear sCap R' op.adjoint = some R ∧ nodupBool R = true ∧ SameSet R L := by
  have ⟨hNdL', _, _⟩ := stepLinear_preserves_nodup_and_cap hNdL hStep
  have hLenEq : R'.length = L'.length := nodup_sameSet_length_eq hNdR' hNdL' hSame
  cases op with
  | compute v =>
    dsimp only [stepLinear] at hStep
    cases hG : linearComputeGuard sCap L v with
    | false => rw [hG] at hStep; cases hStep
    | true =>
      rw [hG] at hStep
      injection hStep with hEq
      subst hEq
      unfold linearComputeGuard at hG
      have hA := (Bool.and_eq_true _ _).mp hG
      have hCap : (v :: L).length ≤ sCap := of_decide_eq_true hA.2
      have hB := (Bool.and_eq_true _ _).mp hA.1
      have hNotIn : (!(memNat v L)) = true := hB.2
      have hC := (Bool.and_eq_true _ _).mp hB.1
      have hPos : decide (1 ≤ v) = true := hC.1
      have hPar : linearParentLive L v = true := hC.2
      have hAbsL : memNat v L = false := by
        cases hm : memNat v L with
        | false => rfl
        | true => rw [hm] at hNotIn; cases hNotIn
      have hvR' : memNat v R' = true := by
        rw [hSame v]
        exact memNat_cons_self v L
      have hParR' : linearParentLive R' v = true := by
        rw [linearParentLive_sameSet hSame v, linearParentLive_cons_self L v]
        exact hPar
      have hCapR' : decide (R'.length ≤ sCap) = true := decide_eq_true (hLenEq ▸ hCap)
      refine ⟨eraseNode v R', ?_, nodupBool_eraseNode v R' hNdR', ?_⟩
      · dsimp only [PebbleOp.adjoint, stepLinear]
        have hUG : linearUncomputeGuard sCap R' v = true := by
          unfold linearUncomputeGuard
          rw [hPos, hParR', hvR', hCapR']
          rfl
        rw [hUG]
      · intro u
        by_cases huv : u = v
        · subst huv
          rw [memNat_eraseNode_self u R', hAbsL]
        · rw [memNat_eraseNode_of_ne huv R', hSame u, memNat_cons_of_ne huv L]
  | uncompute v =>
    dsimp only [stepLinear] at hStep
    cases hG : linearUncomputeGuard sCap L v with
    | false => rw [hG] at hStep; cases hStep
    | true =>
      rw [hG] at hStep
      injection hStep with hEq
      subst hEq
      unfold linearUncomputeGuard at hG
      have hA := (Bool.and_eq_true _ _).mp hG
      have hCapL : L.length ≤ sCap := of_decide_eq_true hA.2
      have hB := (Bool.and_eq_true _ _).mp hA.1
      have hvL : memNat v L = true := hB.2
      have hC := (Bool.and_eq_true _ _).mp hB.1
      have hPos : decide (1 ≤ v) = true := hC.1
      have hPar : linearParentLive L v = true := hC.2
      have hvR' : memNat v R' = false := by
        rw [hSame v]
        exact memNat_eraseNode_self v L
      have hParR' : linearParentLive R' v = true := by
        rw [linearParentLive_sameSet hSame v, linearParentLive_erase_self L v]
        exact hPar
      have hEraseLen := eraseNode_length_add_one_of_nodup v L hNdL hvL
      have hConsCap : (v :: R').length ≤ sCap := by
        simp only [List.length_cons]
        omega
      refine ⟨v :: R', ?_, ?_, ?_⟩
      · dsimp only [PebbleOp.adjoint, stepLinear]
        have hCG : linearComputeGuard sCap R' v = true := by
          unfold linearComputeGuard
          rw [hPos, hParR', hvR', decide_eq_true hConsCap]
          rfl
        rw [hCG]
      · unfold nodupBool
        rw [hvR', hNdR']
        rfl
      · intro u
        by_cases huv : u = v
        · subst huv
          rw [memNat_cons_self u R', hvL]
        · rw [memNat_cons_of_ne huv R', hSame u, memNat_eraseNode_of_ne huv L]

private theorem replayLinear_append {sCap : Nat} (ops1 ops2 : List PebbleOp) (L mid : List Nat)
    (h1 : replayLinear sCap L ops1 = some mid) :
    replayLinear sCap L (ops1 ++ ops2) = replayLinear sCap mid ops2 := by
  induction ops1 generalizing L with
  | nil =>
    unfold replayLinear at h1
    cases hDec : decide (L.length ≤ sCap) with
    | false => rw [hDec] at h1; cases h1
    | true =>
      rw [hDec] at h1
      injection h1 with hEq
      subst hEq
      rfl
  | cons op rest ih =>
    unfold replayLinear at h1
    simp only [List.cons_append, replayLinear]
    cases hStep : stepLinear sCap L op with
    | none => rw [hStep] at h1; cases h1
    | some nxt =>
      rw [hStep] at h1
      exact ih nxt h1

private theorem map_reverse_adjoint (xs : List PebbleOp) :
    adjointTrace xs = (xs.reverse).map PebbleOp.adjoint := rfl

private theorem adjointTrace_cons (op : PebbleOp) (ops : List PebbleOp) :
    adjointTrace (op :: ops) = adjointTrace ops ++ [op.adjoint] := by
  unfold adjointTrace
  rw [List.reverse_cons, List.map_append]
  rfl

private theorem replayLinear_adjoint_sameSet {sCap : Nat} (ops : List PebbleOp) :
    ∀ (L mid R' : List Nat),
      nodupBool L = true →
      replayLinear sCap L ops = some mid →
      nodupBool R' = true →
      SameSet R' mid →
      ∃ R, replayLinear sCap R' (adjointTrace ops) = some R ∧ nodupBool R = true ∧ SameSet R L := by
  induction ops with
  | nil =>
    intro L mid R' hNdL hRep hNdR' hSame
    unfold replayLinear at hRep
    cases hDec : decide (L.length ≤ sCap) with
    | false => rw [hDec] at hRep; cases hRep
    | true =>
      rw [hDec] at hRep
      injection hRep with hEq
      subst hEq
      have hLenEq : R'.length = L.length := nodup_sameSet_length_eq hNdR' hNdL hSame
      have hCapR' : R'.length ≤ sCap := hLenEq ▸ of_decide_eq_true hDec
      refine ⟨R', ?_, hNdR', hSame⟩
      unfold adjointTrace replayLinear
      simp [decide_eq_true hCapR']
  | cons op rest ih =>
    intro L mid R' hNdL hRep hNdR' hSame
    unfold replayLinear at hRep
    cases hStep : stepLinear sCap L op with
    | none => rw [hStep] at hRep; cases hRep
    | some L1 =>
      rw [hStep] at hRep
      have ⟨hNdL1, _, hCapL⟩ := stepLinear_preserves_nodup_and_cap hNdL hStep
      obtain ⟨R1, hRepTail, hNdR1, hSame1⟩ := ih L1 mid R' hNdL1 hRep hNdR' hSame
      obtain ⟨R0, hStepAdj, hNdR0, hSame0⟩ := stepLinear_adjoint_sameSet hNdL hStep hNdR1 hSame1
      refine ⟨R0, ?_, hNdR0, hSame0⟩
      rw [adjointTrace_cons, replayLinear_append (adjointTrace rest) [op.adjoint] R' R1 hRepTail]
      unfold replayLinear
      rw [hStepAdj]
      have hLen0 : R0.length = L.length := nodup_sameSet_length_eq hNdR0 hNdL hSame0
      have hCapR0 : R0.length ≤ sCap := hLen0 ▸ hCapL
      unfold replayLinear
      simp [decide_eq_true hCapR0]

-- ============================================================================
-- PRIVATE ENGINE B: Relativized `TraceAbove` Doorway Cut & All-`S` `2^S` Proof
-- ============================================================================

private def countAbove (a : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if a < x then 1 else 0) + countAbove a xs

private def countBand (a b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if a < x ∧ x ≤ b then 1 else 0) + countBand a b xs

private def bandFilter (b : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if x ≤ b then x :: bandFilter b xs else bandFilter b xs

private theorem countAbove_le_length (a : Nat) (L : List Nat) :
    countAbove a L ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold countAbove
    by_cases h : a < x
    · simp [h]; omega
    · simp [h]; omega

private theorem countAbove_split (a b : Nat) (hab : a ≤ b) (L : List Nat) :
    countAbove a L = countBand a b L + countAbove b L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold countAbove countBand
    rw [ih]
    by_cases h1 : a < x
    · by_cases h2 : x ≤ b
      · have hNot : ¬ (b < x) := by omega
        simp [h1, h2, hNot]
        omega
      · have hGt : b < x := by omega
        simp [h1, h2, hGt]
        omega
    · have hNotB : ¬ (b < x) := by omega
      simp [h1, hNotB]

private theorem countAbove_bandFilter (a b : Nat) (L : List Nat) :
    countAbove a (bandFilter b L) = countBand a b L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold bandFilter countBand
    by_cases h2 : x ≤ b
    · simp only [ite_eq_left h2, countAbove, ih]
      by_cases h1 : a < x
      · simp [h1, h2]
      · simp [h1]
    · simp only [ite_eq_right h2, ih]
      have hNot : ¬ (a < x ∧ x ≤ b) := fun h => h2 h.2
      simp [hNot]

private theorem memNat_bandFilter (b u : Nat) (L : List Nat) :
    memNat u (bandFilter b L) = (memNat u L && decide (u ≤ b)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold bandFilter
    by_cases hxb : x ≤ b
    · simp only [ite_eq_left hxb, memNat, ih]
      cases hxu : (x == u) with
      | true =>
        have hEq : x = u := eq_of_beq hxu
        subst hEq
        simp [decide_eq_true hxb]
      | false => simp
    · simp only [ite_eq_right hxb, ih, memNat]
      cases hxu : (x == u) with
      | true =>
        have hEq : x = u := eq_of_beq hxu
        subst hEq
        simp [decide_eq_false hxb]
      | false => simp

private theorem nodupBool_bandFilter (b : Nat) (L : List Nat) (hNd : nodupBool L = true) :
    nodupBool (bandFilter b L) = true := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold nodupBool at hNd
    have h1 := ((Bool.and_eq_true _ _).mp hNd).1
    have h2 := ((Bool.and_eq_true _ _).mp hNd).2
    have hAbs : memNat x xs = false := by
      cases hm : memNat x xs with
      | false => rfl
      | true => rw [hm] at h1; cases h1
    unfold bandFilter
    by_cases hxb : x ≤ b
    · simp only [ite_eq_left hxb, nodupBool]
      rw [memNat_bandFilter, hAbs, ih h2]
      rfl
    · simp only [ite_eq_right hxb]
      exact ih h2

private theorem countAbove_eq_zero_of_all_false (a : Nat) (L : List Nat)
    (hAll : ∀ u, a < u → memNat u L = false) :
    countAbove a L = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold countAbove
    by_cases hax : a < x
    · have hxF := hAll x hax
      rw [memNat_cons_self x xs] at hxF
      cases hxF
    · simp only [ite_eq_right hax, Nat.zero_add]
      refine ih (fun u hu => ?_)
      have hNe : u ≠ x := by omega
      have hCons := hAll u hu
      rwa [memNat_cons_of_ne hNe xs] at hCons

private theorem countAbove_eq_zero_imp_mem_false (a u : Nat) (L : List Nat)
    (hZero : countAbove a L = 0) (hGt : a < u) :
    memNat u L = false := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold countAbove at hZero
    by_cases hax : a < x
    · simp [hax] at hZero
    · simp [hax] at hZero
      have hNe : u ≠ x := by omega
      rw [memNat_cons_of_ne hNe xs]
      exact ih hZero

private theorem countAbove_le_one_of_nodup_singleton (b : Nat) (L : List Nat)
    (hNd : nodupBool L = true)
    (hOnly : ∀ u, b < u → u ≠ b + 1 → memNat u L = false) :
    countAbove b L ≤ 1 := by
  induction L with
  | nil => exact Nat.zero_le 1
  | cons x xs ih =>
    unfold nodupBool at hNd
    have h1 := ((Bool.and_eq_true _ _).mp hNd).1
    have h2 := ((Bool.and_eq_true _ _).mp hNd).2
    have hAbs : memNat x xs = false := by
      cases hm : memNat x xs with
      | false => rfl
      | true => rw [hm] at h1; cases h1
    unfold countAbove
    by_cases hbx : b < x
    · by_cases hxEq : x = b + 1
      · subst hxEq
        have hTailZero : countAbove b xs = 0 := by
          refine countAbove_eq_zero_of_all_false b xs (fun u hu => ?_)
          by_cases huEq : u = b + 1
          · subst huEq
            exact hAbs
          · have hCons := hOnly u hu huEq
            rwa [memNat_cons_of_ne huEq xs] at hCons
        simp [hbx, hTailZero]
      · have hxF := hOnly x hbx hxEq
        rw [memNat_cons_self x xs] at hxF
        cases hxF
    · simp only [ite_eq_right hbx, Nat.zero_add]
      refine ih h2 (fun u hu huNe => ?_)
      have hNeX : u ≠ x := by omega
      have hCons := hOnly u hu huNe
      rwa [memNat_cons_of_ne hNeX xs] at hCons

private theorem countBand_pos_of_mem (a b u : Nat) (L : List Nat)
    (hu1 : a < u) (hu2 : u ≤ b) (hMem : memNat u L = true) :
    1 ≤ countBand a b L := by
  induction L with
  | nil => cases hMem
  | cons x xs ih =>
    unfold countBand
    by_cases hIn : a < x ∧ x ≤ b
    · rw [ite_eq_left hIn]
      omega
    · rw [ite_eq_right hIn, Nat.zero_add]
      have hNe : u ≠ x := fun hEq => hIn ⟨hEq ▸ hu1, hEq ▸ hu2⟩
      rw [memNat_cons_of_ne hNe xs] at hMem
      exact ih hMem

private theorem countBand_pos_exists_witness (a b : Nat) (L : List Nat)
    (hPos : 1 ≤ countBand a b L) :
    ∃ y, memNat y L = true ∧ a < y ∧ y ≤ b := by
  induction L with
  | nil =>
    unfold countBand at hPos
    omega
  | cons x xs ih =>
    unfold countBand at hPos
    by_cases hIn : a < x ∧ x ≤ b
    · exact ⟨x, memNat_cons_self x xs, hIn.1, hIn.2⟩
    · rw [ite_eq_right hIn, Nat.zero_add] at hPos
      obtain ⟨y, hyMem, hy1, hy2⟩ := ih hPos
      refine ⟨y, ?_, hy1, hy2⟩
      unfold memNat
      rw [hyMem, Bool.or_true]

private def StepAbove (a sCap : Nat) (L L' : List Nat) : Prop :=
  nodupBool L = true ∧
  nodupBool L' = true ∧
  countAbove a L ≤ sCap ∧
  countAbove a L' ≤ sCap ∧
  ((∀ u, a < u → memNat u L' = memNat u L) ∨
    ∃ v, a < v ∧
      (∀ w, v = w + 1 → a < w → memNat w L = true ∧ memNat w L' = true) ∧
      ((memNat v L = false ∧ memNat v L' = true) ∨ (memNat v L = true ∧ memNat v L' = false)) ∧
      (∀ u, a < u → u ≠ v → memNat u L' = memNat u L))

private theorem stepAbove_symm {a sCap : Nat} {L L' : List Nat}
    (h : StepAbove a sCap L L') :
    StepAbove a sCap L' L := by
  rcases h with ⟨hNd1, hNd2, hc1, hc2, hAct⟩
  refine ⟨hNd2, hNd1, hc2, hc1, ?_⟩
  rcases hAct with hNoop | ⟨v, hvGt, hParent, hToggle, hOther⟩
  · exact Or.inl (fun u hu => (hNoop u hu).symm)
  · refine Or.inr ⟨v, hvGt, ?_, ?_, ?_⟩
    · intro w hw haw
      exact ⟨(hParent w hw haw).2, (hParent w hw haw).1⟩
    · rcases hToggle with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    · intro u hu hNe
      exact (hOther u hu hNe).symm

private theorem stepAbove_upper_proj {a b sCap s' : Nat} {L L' : List Nat}
    (hab : a ≤ b)
    (hStep : StepAbove a sCap L L')
    (hL : countAbove b L ≤ s')
    (hL' : countAbove b L' ≤ s') :
    StepAbove b s' L L' := by
  rcases hStep with ⟨hNd1, hNd2, _, _, hNoop | ⟨v, hvGt, hParent, hToggle, hOther⟩⟩
  · exact ⟨hNd1, hNd2, hL, hL', Or.inl (fun u hu => hNoop u (Nat.lt_of_le_of_lt hab hu))⟩
  · refine ⟨hNd1, hNd2, hL, hL', ?_⟩
    by_cases hvb : b < v
    · refine Or.inr ⟨v, hvb, ?_, hToggle, ?_⟩
      · intro w hw hbw
        exact hParent w hw (Nat.lt_of_le_of_lt hab hbw)
      · intro u hu hNe
        exact hOther u (Nat.lt_of_le_of_lt hab hu) hNe
    · refine Or.inl (fun u hu => ?_)
      have hNe : u ≠ v := by omega
      exact hOther u (Nat.lt_of_le_of_lt hab hu) hNe

private theorem stepAbove_band_proj {a b sCap s' : Nat} {L L' : List Nat}
    (hStep : StepAbove a sCap L L')
    (hL : countBand a b L ≤ s')
    (hL' : countBand a b L' ≤ s') :
    StepAbove a s' (bandFilter b L) (bandFilter b L') := by
  rcases hStep with ⟨hNd1, hNd2, _, _, hAct⟩
  refine ⟨nodupBool_bandFilter b L hNd1, nodupBool_bandFilter b L' hNd2,
    by rw [countAbove_bandFilter]; exact hL,
    by rw [countAbove_bandFilter]; exact hL', ?_⟩
  rcases hAct with hNoop | ⟨v, hvGt, hParent, hToggle, hOther⟩
  · refine Or.inl (fun u hu => ?_)
    rw [memNat_bandFilter, memNat_bandFilter, hNoop u hu]
  · by_cases hvb : v ≤ b
    · refine Or.inr ⟨v, hvGt, ?_, ?_, ?_⟩
      · intro w hw haw
        have hwb : w ≤ b := by omega
        have hp := hParent w hw haw
        rw [memNat_bandFilter, memNat_bandFilter, decide_eq_true hwb]
        simp [hp.1, hp.2]
      · rw [memNat_bandFilter, memNat_bandFilter, decide_eq_true hvb]
        simp [hToggle]
      · intro u hu hNe
        rw [memNat_bandFilter, memNat_bandFilter, hOther u hu hNe]
    · refine Or.inl (fun u hu => ?_)
      by_cases hub : u ≤ b
      · have hNe : u ≠ v := by omega
        rw [memNat_bandFilter, memNat_bandFilter, hOther u hu hNe]
      · rw [memNat_bandFilter, memNat_bandFilter, decide_eq_false hub]
        simp

private inductive TraceAbove (a sCap : Nat) : List Nat → List Nat → Prop
  | refl (L : List Nat) (hNd : nodupBool L = true) (hCap : countAbove a L ≤ sCap) :
      TraceAbove a sCap L L
  | snoc {L₀ L L' : List Nat} (hPrev : TraceAbove a sCap L₀ L) (hStep : StepAbove a sCap L L') :
      TraceAbove a sCap L₀ L'

private theorem traceAbove_trans {a sCap : Nat} {L₀ L₁ L₂ : List Nat}
    (h1 : TraceAbove a sCap L₀ L₁) (h2 : TraceAbove a sCap L₁ L₂) :
    TraceAbove a sCap L₀ L₂ := by
  induction h2 with
  | refl _ _ => exact h1
  | snoc _ hStep ih => exact TraceAbove.snoc ih hStep

private theorem traceAbove_end_nodup_cap {a sCap : Nat} {L₀ L₁ : List Nat}
    (h : TraceAbove a sCap L₀ L₁) : nodupBool L₁ = true ∧ countAbove a L₁ ≤ sCap := by
  cases h with
  | refl hNd hCap => exact ⟨hNd, hCap⟩
  | snoc _ hStep => exact ⟨hStep.2.1, hStep.2.2.2.1⟩

private theorem traceAbove_reverse {a sCap : Nat} {L₀ L₁ : List Nat}
    (h : TraceAbove a sCap L₀ L₁) : TraceAbove a sCap L₁ L₀ := by
  induction h with
  | refl hNd hCap => exact TraceAbove.refl L₀ hNd hCap
  | snoc _ hStep ih =>
    have hSingle : TraceAbove a sCap _ _ :=
      TraceAbove.snoc (TraceAbove.refl _ hStep.2.1 hStep.2.2.2.1) (stepAbove_symm hStep)
    exact traceAbove_trans hSingle ih

private theorem stepAbove_enter_doorway {a b sCap : Nat} {L L' : List Nat}
    (hab : a < b)
    (hStep : StepAbove a sCap L L')
    (hZero : countAbove b L = 0)
    (hPos : 1 ≤ countAbove b L') :
    memNat b L = true ∧ memNat b L' = true ∧ countAbove b L' ≤ 1 := by
  rcases hStep with ⟨_, hNd2, _, _, hNoop | ⟨v, _, hParent, hToggle, hOther⟩⟩
  · exfalso
    have hZ' : countAbove b L' = 0 := by
      refine countAbove_eq_zero_of_all_false b L' (fun u hu => ?_)
      rw [hNoop u (Nat.lt_trans hab hu)]
      exact countAbove_eq_zero_imp_mem_false b u L hZero hu
    omega
  · by_cases hvb : v ≤ b
    · exfalso
      have hZ' : countAbove b L' = 0 := by
        refine countAbove_eq_zero_of_all_false b L' (fun u hu => ?_)
        have hNe : u ≠ v := by omega
        rw [hOther u (Nat.lt_trans hab hu) hNe]
        exact countAbove_eq_zero_imp_mem_false b u L hZero hu
      omega
    · by_cases hvEq : v = b + 1
      · subst hvEq
        have hp := hParent b rfl hab
        have hLe1 : countAbove b L' ≤ 1 := by
          refine countAbove_le_one_of_nodup_singleton b L' hNd2 (fun u hu huNe => ?_)
          rw [hOther u (Nat.lt_trans hab hu) huNe]
          exact countAbove_eq_zero_imp_mem_false b u L hZero hu
        exact ⟨hp.1, hp.2, hLe1⟩
      · exfalso
        cases v with
        | zero => omega
        | succ w =>
          have hbw : b < w := by omega
          have hp := hParent w rfl (Nat.lt_trans hab hbw)
          have hwF := countAbove_eq_zero_imp_mem_false b w L hZero hbw
          rw [hwF] at hp
          exact Bool.noConfusion hp.1

private def DoorwayInv (a b s : Nat) (L : List Nat) : Prop :=
  (countAbove b L = 0 ∧ nodupBool L = true ∧ countAbove a L ≤ s + 1) ∨
  (1 ≤ countAbove b L ∧
    ∃ L_pre L_enter : List Nat,
      countAbove b L_pre = 0 ∧
      memNat b L_enter = true ∧
      TraceAbove a s (bandFilter b L_enter) (bandFilter b L) ∧
      TraceAbove b s L_pre L)

private theorem build_doorwayInv (s a : Nat) {L₀ L_end : List Nat}
    (ih : ∀ (a' : Nat) {M₀ M_end : List Nat},
      TraceAbove a' s M₀ M_end → countAbove a' M₀ = 0 →
      ∀ u, a' < u → memNat u M_end = true → u < a' + 2 ^ s)
    (hZero0 : countAbove a L₀ = 0)
    (hTr : TraceAbove a (s + 1) L₀ L_end) :
    DoorwayInv a (a + 2 ^ s) s L_end := by
  have hPowPos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have habLt : a < a + 2 ^ s := by omega
  have habLe : a ≤ a + 2 ^ s := Nat.le_of_lt habLt
  induction hTr with
  | refl hNd hCap =>
    refine Or.inl ⟨?_, hNd, hCap⟩
    have hSplit := countAbove_split a (a + 2 ^ s) habLe L₀
    omega
  | @snoc L L' _ hStep ihTr =>
    have ⟨hNdL, hNdL', _, hCapL', _⟩ := hStep
    rcases ihTr with ⟨hZb, _, _⟩ | ⟨_, L_pre, L_enter, hPre0, hMemEnter, hBandTr, hUpTr⟩
    · by_cases hZ' : countAbove (a + 2 ^ s) L' = 0
      · exact Or.inl ⟨hZ', hNdL', hCapL'⟩
      · have hPos' : 1 ≤ countAbove (a + 2 ^ s) L' := by omega
        have ⟨_, hMemBL', hLe1'⟩ := stepAbove_enter_doorway habLt hStep hZb hPos'
        have hSplit' := countAbove_split a (a + 2 ^ s) habLe L'
        have hBandIn' : 1 ≤ countBand a (a + 2 ^ s) L' :=
          countBand_pos_of_mem a (a + 2 ^ s) (a + 2 ^ s) L' habLt (Nat.le_refl _) hMemBL'
        have hBandCap' : countBand a (a + 2 ^ s) L' ≤ s := by omega
        have hUpCapL : countAbove (a + 2 ^ s) L ≤ s := by omega
        have hUpCapL' : countAbove (a + 2 ^ s) L' ≤ s := by omega
        have hReflBand : TraceAbove a s (bandFilter (a + 2 ^ s) L') (bandFilter (a + 2 ^ s) L') :=
          TraceAbove.refl _ (nodupBool_bandFilter (a + 2 ^ s) L' hNdL')
            (by rw [countAbove_bandFilter]; exact hBandCap')
        have hStepUp : StepAbove (a + 2 ^ s) s L L' :=
          stepAbove_upper_proj habLe hStep hUpCapL hUpCapL'
        have hTrUp : TraceAbove (a + 2 ^ s) s L L' :=
          TraceAbove.snoc (TraceAbove.refl L hNdL hUpCapL) hStepUp
        exact Or.inr ⟨hPos', L, L', hZb, hMemBL', hReflBand, hTrUp⟩
    · by_cases hZ' : countAbove (a + 2 ^ s) L' = 0
      · exact Or.inl ⟨hZ', hNdL', hCapL'⟩
      · have hPos' : 1 ≤ countAbove (a + 2 ^ s) L' := by omega
        have hSplit' := countAbove_split a (a + 2 ^ s) habLe L'
        have hBandCap' : countBand a (a + 2 ^ s) L' ≤ s := by omega
        have ⟨_, hBandCapPrev⟩ := traceAbove_end_nodup_cap hBandTr
        rw [countAbove_bandFilter] at hBandCapPrev
        have hStepBand : StepAbove a s (bandFilter (a + 2 ^ s) L) (bandFilter (a + 2 ^ s) L') :=
          stepAbove_band_proj hStep hBandCapPrev hBandCap'
        have hBandTr' := TraceAbove.snoc hBandTr hStepBand
        have hBandPos' : 1 ≤ countBand a (a + 2 ^ s) L' := by
          by_cases hBP : 1 ≤ countBand a (a + 2 ^ s) L'
          · exact hBP
          · exfalso
            have hBZ : countAbove a (bandFilter (a + 2 ^ s) L') = 0 := by
              rw [countAbove_bandFilter]; omega
            have hRev := traceAbove_reverse hBandTr'
            have hMemEnterBand : memNat (a + 2 ^ s) (bandFilter (a + 2 ^ s) L_enter) = true := by
              rw [memNat_bandFilter, hMemEnter, decide_eq_true (Nat.le_refl _)]
              rfl
            have hLt := ih a hRev hBZ (a + 2 ^ s) habLt hMemEnterBand
            omega
        have hUpCap' : countAbove (a + 2 ^ s) L' ≤ s := by omega
        have ⟨_, hUpCapPrev⟩ := traceAbove_end_nodup_cap hUpTr
        have hStepUp : StepAbove (a + 2 ^ s) s L L' :=
          stepAbove_upper_proj habLe hStep hUpCapPrev hUpCap'
        have hUpTr' := TraceAbove.snoc hUpTr hStepUp
        exact Or.inr ⟨hPos', L_pre, L_enter, hPre0, hMemEnter, hBandTr', hUpTr'⟩

private theorem traceAbove_universal_bounds (sCap : Nat) :
    ∀ (a : Nat) {L₀ L_end : List Nat},
      TraceAbove a sCap L₀ L_end →
      countAbove a L₀ = 0 →
      ∀ u, a < u → memNat u L_end = true → u < a + 2 ^ sCap := by
  induction sCap with
  | zero =>
    intro a L₀ L_end hTr _ u hu hMem
    have ⟨_, hCapEnd⟩ := traceAbove_end_nodup_cap hTr
    have hZeroEnd : countAbove a L_end = 0 := by omega
    have hF := countAbove_eq_zero_imp_mem_false a u L_end hZeroEnd hu
    rw [hF] at hMem
    cases hMem
  | succ s ih =>
    intro a L₀ L_end hTr hZero0 u hu hMemEnd
    let b := a + 2 ^ s
    have hInv : DoorwayInv a b s L_end := build_doorwayInv s a ih hZero0 hTr
    have hPowSucc : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by
      rw [Nat.pow_succ]
      omega
    rcases hInv with ⟨hZb, _, _⟩ | ⟨_, L_pre, _, hPre0, _, _, hUpTr⟩
    · by_cases hub : u ≤ b
      · omega
      · have hGtB : b < u := by omega
        have hF := countAbove_eq_zero_imp_mem_false b u L_end hZb hGtB
        rw [hF] at hMemEnd
        cases hMemEnd
    · by_cases hub : u ≤ b
      · omega
      · have hGtB : b < u := by omega
        have hLtUp := ih b hUpTr hPre0 u hGtB hMemEnd
        omega

private theorem traceAbove_nonempty_min_le_half (s a : Nat) {L₀ L_end : List Nat}
    (hTr : TraceAbove a (s + 1) L₀ L_end)
    (hZero0 : countAbove a L₀ = 0)
    (hNonempty : 1 ≤ countAbove a L_end) :
    ∃ y, memNat y L_end = true ∧ a < y ∧ y ≤ a + 2 ^ s := by
  let b := a + 2 ^ s
  have hPowPos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have habLt : a < b := by omega
  have habLe : a ≤ b := Nat.le_of_lt habLt
  have hInv : DoorwayInv a b s L_end :=
    build_doorwayInv s a (traceAbove_universal_bounds s) hZero0 hTr
  have hBandPos : 1 ≤ countBand a b L_end := by
    rcases hInv with ⟨hZbEnd, _, _⟩ | ⟨_, _, L_enter, _, hMemEnter, hBandTr, _⟩
    · have hSplit := countAbove_split a b habLe L_end
      omega
    · by_cases hBP : 1 ≤ countBand a b L_end
      · exact hBP
      · exfalso
        have hBZ : countAbove a (bandFilter b L_end) = 0 := by
          rw [countAbove_bandFilter]; omega
        have hMemEnterBand : memNat b (bandFilter b L_enter) = true := by
          rw [memNat_bandFilter, hMemEnter, decide_eq_true (Nat.le_refl b)]; rfl
        have hLt := traceAbove_universal_bounds s a (traceAbove_reverse hBandTr) hBZ
          b habLt hMemEnterBand
        omega
  exact countBand_pos_exists_witness a b L_end hBandPos

/-- Bridge from concrete `stepLinear` / `replayLinear` to `StepAbove 0 sCap` / `TraceAbove 0 sCap`
    plus positive-element preservation (`∀ u ∈ L, 1 ≤ u`). -/
private def allPos (L : List Nat) : Prop :=
  ∀ u, memNat u L = true → 1 ≤ u

private theorem stepLinear_to_stepAbove_zero {sCap : Nat} {L L' : List Nat} {op : PebbleOp}
    (hNd : nodupBool L = true) (hPosL : allPos L)
    (hStep : stepLinear sCap L op = some L') :
    StepAbove 0 sCap L L' ∧ allPos L' := by
  have ⟨hNd', hCap', hCap⟩ := stepLinear_preserves_nodup_and_cap hNd hStep
  cases op with
  | compute v =>
    dsimp only [stepLinear] at hStep
    cases hG : linearComputeGuard sCap L v with
    | false => rw [hG] at hStep; cases hStep
    | true =>
      rw [hG] at hStep
      injection hStep with hEq
      subst hEq
      unfold linearComputeGuard at hG
      have hA := (Bool.and_eq_true _ _).mp hG
      have hB := (Bool.and_eq_true _ _).mp hA.1
      have hNotIn : (!(memNat v L)) = true := hB.2
      have hC := (Bool.and_eq_true _ _).mp hB.1
      have hv1 : 1 ≤ v := of_decide_eq_true hC.1
      have hPar : linearParentLive L v = true := hC.2
      have hAbsL : memNat v L = false := by
        cases hm : memNat v L with
        | false => rfl
        | true => rw [hm] at hNotIn; cases hNotIn
      refine ⟨⟨hNd, hNd', Nat.le_trans (countAbove_le_length 0 L) hCap,
        Nat.le_trans (countAbove_le_length 0 (v :: L)) hCap', Or.inr ⟨v, by omega, ?_, ?_, ?_⟩⟩, ?_⟩
      · intro w hw h0w
        cases w with
        | zero => omega
        | succ m =>
          have hEqV : v = m + 2 := by omega
          subst hEqV
          unfold linearParentLive at hPar
          exact ⟨hPar, by rw [memNat_cons_of_ne (by omega) L]; exact hPar⟩
      · exact Or.inl ⟨hAbsL, memNat_cons_self v L⟩
      · intro u _ hNe
        exact memNat_cons_of_ne hNe L
      · intro u hu
        by_cases huv : u = v
        · omega
        · rw [memNat_cons_of_ne huv L] at hu
          exact hPosL u hu
  | uncompute v =>
    dsimp only [stepLinear] at hStep
    cases hG : linearUncomputeGuard sCap L v with
    | false => rw [hG] at hStep; cases hStep
    | true =>
      rw [hG] at hStep
      injection hStep with hEq
      subst hEq
      unfold linearUncomputeGuard at hG
      have hA := (Bool.and_eq_true _ _).mp hG
      have hB := (Bool.and_eq_true _ _).mp hA.1
      have hvL : memNat v L = true := hB.2
      have hC := (Bool.and_eq_true _ _).mp hB.1
      have hv1 : 1 ≤ v := of_decide_eq_true hC.1
      have hPar : linearParentLive L v = true := hC.2
      refine ⟨⟨hNd, hNd', Nat.le_trans (countAbove_le_length 0 L) hCap,
        Nat.le_trans (countAbove_le_length 0 (eraseNode v L)) hCap', Or.inr ⟨v, by omega, ?_, ?_, ?_⟩⟩, ?_⟩
      · intro w hw h0w
        cases w with
        | zero => omega
        | succ m =>
          have hEqV : v = m + 2 := by omega
          subst hEqV
          unfold linearParentLive at hPar
          exact ⟨hPar, by rw [memNat_eraseNode_of_ne (by omega) L]; exact hPar⟩
      · exact Or.inr ⟨hvL, memNat_eraseNode_self v L⟩
      · intro u _ hNe
        exact memNat_eraseNode_of_ne hNe L
      · intro u hu
        by_cases huv : u = v
        · rw [huv, memNat_eraseNode_self v L] at hu; cases hu
        · rw [memNat_eraseNode_of_ne huv L] at hu
          exact hPosL u hu

private theorem replayLinear_to_traceAbove_zero {sCap : Nat} (ops : List PebbleOp) :
    ∀ (L finalLive : List Nat),
      nodupBool L = true →
      allPos L →
      replayLinear sCap L ops = some finalLive →
      TraceAbove 0 sCap L finalLive ∧ allPos finalLive := by
  induction ops with
  | nil =>
    intro L finalLive hNd hPosL hRep
    unfold replayLinear at hRep
    cases hDec : decide (L.length ≤ sCap) with
    | false => rw [hDec] at hRep; cases hRep
    | true =>
      rw [hDec] at hRep
      injection hRep with hEq
      subst hEq
      exact ⟨TraceAbove.refl L hNd (Nat.le_trans (countAbove_le_length 0 L) (of_decide_eq_true hDec)), hPosL⟩
  | cons op rest ih =>
    intro L finalLive hNd hPosL hRep
    unfold replayLinear at hRep
    cases hStep : stepLinear sCap L op with
    | none => rw [hStep] at hRep; cases hRep
    | some L1 =>
      rw [hStep] at hRep
      have ⟨hStepAb, hPos1⟩ := stepLinear_to_stepAbove_zero hNd hPosL hStep
      have ⟨hTrTail, hPosEnd⟩ := ih L1 finalLive hStepAb.2.1 hPos1 hRep
      have hHead : TraceAbove 0 sCap L L1 :=
        TraceAbove.snoc (TraceAbove.refl L hNd hStepAb.2.2.1) hStepAb
      exact ⟨traceAbove_trans hHead hTrTail, hPosEnd⟩

-- ============================================================================
-- PRIVATE ENGINE C: `F_2` Double-Sum Fubini Swap & Cohomological `H^1` Proofs
-- ============================================================================

private theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_four_swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem bool_and_xor_distrib_left (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_xor_distrib_right (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xorRange_congr (n : Nat) (f g : Nat → Bool)
    (hEq : ∀ i, i < n → f i = g i) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold xorRange
    rw [ih (fun i hi => hEq i (Nat.lt_succ_of_lt hi)), hEq k (Nat.lt_succ_self k)]

private theorem xorRange_const_false (n : Nat) :
    xorRange n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold xorRange
    rw [ih]
    rfl

private theorem xorRange_and_left (n : Nat) (b : Bool) (f : Nat → Bool) :
    (b && xorRange n f) = xorRange n (fun i => b && f i) := by
  induction n with
  | zero =>
    unfold xorRange
    cases b <;> rfl
  | succ k ih =>
    unfold xorRange
    rw [bool_and_xor_distrib_left, ih]

private theorem xorRange_and_right (n : Nat) (f : Nat → Bool) (b : Bool) :
    (xorRange n f && b) = xorRange n (fun i => f i && b) := by
  induction n with
  | zero =>
    unfold xorRange
    cases b <;> rfl
  | succ k ih =>
    unfold xorRange
    rw [bool_and_xor_distrib_right, ih]

private theorem xorRange_xor_distrib (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold xorRange
    rw [ih, bool_xor_four_swap]

private theorem xorRange_comm (m n : Nat) (F : Nat → Nat → Bool) :
    xorRange m (fun c => xorRange n (fun v => F c v)) =
      xorRange n (fun v => xorRange m (fun c => F c v)) := by
  induction m with
  | zero =>
    simp only [xorRange]
    exact (xorRange_const_false n).symm
  | succ k ih =>
    simp only [xorRange]
    rw [ih, ← xorRange_xor_distrib]

private theorem allRange_true_iff (n : Nat) (f : Nat → Bool) :
    allRange n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero =>
    unfold allRange
    exact ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ => rfl⟩
  | succ k ih =>
    unfold allRange
    constructor
    · intro h i hi
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      by_cases hik : i < k
      · exact (ih.mp h1) i hik
      · have hEq : i = k := by omega
        subst hEq
        exact h2
    · intro h
      have h1 : allRange k f = true := ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 : f k = true := h k (Nat.lt_succ_self k)
      rw [h1, h2]
      rfl

private theorem xorRange_indicator_lt (n a : Nat) (ha : a < n) :
    xorRange n (fun v => a == v) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ k ih =>
    simp only [xorRange]
    by_cases hak : a < k
    · have hNe : a ≠ k := by omega
      rw [ih hak, (beq_nat_eq_false_iff a k).mpr hNe]
      rfl
    · have hEq : a = k := by omega
      subst hEq
      have hZero : xorRange a (fun v => a == v) = false := by
        rw [xorRange_congr a (fun v => a == v) (fun _ => false)]
        · exact xorRange_const_false a
        · intro v hv
          exact (beq_nat_eq_false_iff a v).mpr (by omega)
      rw [hZero, beq_self_eq_true a]
      rfl

-- ============================================================================
-- PART III: Twelve Public Theorems (`Challenge.lean` <-> `Solution.lean`)
-- ============================================================================

theorem bennett_li_vitanyi_dirty_capacity_upper_bound
    (sCap : Nat) (ops : List PebbleOp) (finalLive : List Nat) (v : Nat)
    (hReplay : replayLinear sCap [] ops = some finalLive)
    (hMem : memNat v finalLive = true) :
    v < 2 ^ sCap := by
  have ⟨hTr, hPosEnd⟩ :=
    replayLinear_to_traceAbove_zero ops [] finalLive rfl (fun _ h => by cases h) hReplay
  have hvPos : 0 < v := hPosEnd v hMem
  have hBound := traceAbove_universal_bounds sCap 0 hTr rfl v hvPos hMem
  omega

theorem bennett_clean_singleton_capacity_upper_bound
    (sCap : Nat) (ops : List PebbleOp) (n : Nat)
    (hReplay : replayLinear sCap [] ops = some [n]) :
    2 * n ≤ 2 ^ sCap := by
  have ⟨hTr, hPosEnd⟩ :=
    replayLinear_to_traceAbove_zero ops [] [n] rfl (fun _ h => by cases h) hReplay
  have hnPos : 1 ≤ n := hPosEnd n (memNat_cons_self n [])
  cases sCap with
  | zero =>
    have hLt := bennett_li_vitanyi_dirty_capacity_upper_bound 0 ops [n] n hReplay (memNat_cons_self n [])
    omega
  | succ s =>
    cases Nat.decLe n (0 + 2 ^ s) with
    | isTrue hLe =>
      rw [Nat.pow_succ]
      omega
    | isFalse hNotLe =>
      exfalso
      have hGt : 0 + 2 ^ s < n := by omega
      have hInv := build_doorwayInv s 0 (traceAbove_universal_bounds s) rfl hTr
      rcases hInv with ⟨hZb, _, _⟩ | ⟨_, _, L_enter, _, hMemEnter, hBandTr, _⟩
      · have hF := countAbove_eq_zero_imp_mem_false (0 + 2 ^ s) n [n] hZb hGt
        rw [memNat_cons_self n []] at hF
        cases hF
      · have hBZ : countAbove 0 (bandFilter (0 + 2 ^ s) [n]) = 0 := by
          rw [countAbove_bandFilter]
          unfold countBand
          split
          · next hIn => exact False.elim (hNotLe hIn.2)
          · rfl
        have hMemEnterBand : memNat (0 + 2 ^ s) (bandFilter (0 + 2 ^ s) L_enter) = true := by
          rw [memNat_bandFilter, hMemEnter, decide_eq_true (Nat.le_refl _)]
          rfl
        have habLt : 0 < 0 + 2 ^ s := by
          have := @Nat.one_le_two_pow s
          omega
        have hLt := traceAbove_universal_bounds s 0 (traceAbove_reverse hBandTr) hBZ
          (0 + 2 ^ s) habLt hMemEnterBand
        omega

theorem dirty_capacity_sharp_S1_S2_S3_S4 :
    (∃ L, replayLinear 1 [] dirtyScheduleS1 = some L ∧ memNat 1 L = true) ∧
    (∃ L, replayLinear 2 [] dirtyScheduleS2 = some L ∧ memNat 3 L = true) ∧
    (∃ L, replayLinear 3 [] dirtyScheduleS3 = some L ∧ memNat 7 L = true) ∧
    (∃ L, replayLinear 4 [] dirtyScheduleS4 = some L ∧ memNat 15 L = true) ∧
    (∀ ops L, replayLinear 3 [] ops = some L → memNat 8 L = false) ∧
    (∀ ops L, replayLinear 4 [] ops = some L → memNat 16 L = false) := by
  refine ⟨⟨[1], by decide, by decide⟩,
    ⟨[3, 2], by decide, by decide⟩,
    ⟨[7, 6, 4], by decide, by decide⟩,
    ⟨[15, 14, 12, 8], by decide, by decide⟩, ?_, ?_⟩
  · intro ops L hRep
    cases hM : memNat 8 L with
    | false => rfl
    | true =>
      have hLt := bennett_li_vitanyi_dirty_capacity_upper_bound 3 ops L 8 hRep hM
      omega
  · intro ops L hRep
    cases hM : memNat 16 L with
    | false => rfl
    | true =>
      have hLt := bennett_li_vitanyi_dirty_capacity_upper_bound 4 ops L 16 hRep hM
      omega

theorem clean_capacity_sharp_and_knuth_levine_25_beats_27 :
    replayLinear 1 [] cleanScheduleS1 = some [1] ∧
    replayLinear 2 [] cleanScheduleS2 = some [2] ∧
    replayLinear 3 [] cleanScheduleS3 = some [4] ∧
    replayLinear 4 [] knuthLevineCleanS4N8 = some [8] ∧
    knuthLevineCleanS4N8.length = 25 ∧
    25 < 3 ^ 3 ∧
    (∀ ops, replayLinear 4 [] ops ≠ some [9]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro ops hRep
  have hLe := bennett_clean_singleton_capacity_upper_bound 4 ops 9 hRep
  omega

theorem reversible_trace_adjoint_roundtrip_to_empty
    (sCap : Nat) (ops : List PebbleOp) (mid : List Nat)
    (hFwd : replayLinear sCap [] ops = some mid) :
    replayLinear sCap [] (ops ++ adjointTrace ops) = some [] := by
  have hNdMid : nodupBool mid = true := by
    have ⟨hTr, _⟩ :=
      replayLinear_to_traceAbove_zero ops [] mid rfl (fun _ h => by cases h) hFwd
    exact (traceAbove_end_nodup_cap hTr).1
  rw [replayLinear_append ops (adjointTrace ops) [] mid hFwd]
  obtain ⟨R, hAdj, _, hSameNil⟩ :=
    replayLinear_adjoint_sameSet ops [] mid mid rfl hFwd hNdMid (sameSet_refl mid)
  rw [sameSet_eq_nil hSameNil] at hAdj
  exact hAdj

theorem cohomological_h1_parity_obstruction_unsat
    (sys : XorConstraintSystem) (y : Nat → Bool)
    (hWit : isCohomologicalH1Witness sys y = true) :
    ∀ assign : Nat → Bool, satisfiesXorSystem sys assign = false := by
  intro assign
  cases hSat : satisfiesXorSystem sys assign with
  | false => rfl
  | true =>
    unfold isCohomologicalH1Witness at hWit
    have ⟨hAllEven, hOddRhs⟩ := (Bool.and_eq_true _ _).mp hWit
    have hEvenVar := (allRange_true_iff sys.numVars _).mp hAllEven
    have hClauseSat := (allRange_true_iff sys.numClauses _).mp hSat
    have hLhsEqRhs :
        xorRange sys.numClauses (fun c => y c && evalClauseParity sys assign c) =
          xorRange sys.numClauses (fun c => y c && sys.rhs c) := by
      refine xorRange_congr sys.numClauses _ _ (fun c hc => ?_)
      have hBeq := hClauseSat c hc
      have hEq : evalClauseParity sys assign c = sys.rhs c := eq_of_beq hBeq
      rw [hEq]
    have hSwap :
        xorRange sys.numClauses (fun c => y c && evalClauseParity sys assign c) =
          xorRange sys.numVars (fun v =>
            (xorRange sys.numClauses (fun c => y c && sys.incidence c v)) && assign v) := by
      calc
        xorRange sys.numClauses (fun c => y c && evalClauseParity sys assign c)
            = xorRange sys.numClauses (fun c =>
                xorRange sys.numVars (fun v => (y c && sys.incidence c v) && assign v)) := by
              refine xorRange_congr sys.numClauses _ _ (fun c _ => ?_)
              unfold evalClauseParity
              rw [xorRange_and_left]
              refine xorRange_congr sys.numVars _ _ (fun v _ => ?_)
              cases y c <;> cases sys.incidence c v <;> cases assign v <;> rfl
        _ = xorRange sys.numVars (fun v =>
              xorRange sys.numClauses (fun c => (y c && sys.incidence c v) && assign v)) :=
            xorRange_comm sys.numClauses sys.numVars _
        _ = xorRange sys.numVars (fun v =>
              (xorRange sys.numClauses (fun c => y c && sys.incidence c v)) && assign v) := by
              refine xorRange_congr sys.numVars _ _ (fun v _ => ?_)
              exact (xorRange_and_right sys.numClauses _ (assign v)).symm
    have hZeroLhs :
        xorRange sys.numVars (fun v =>
          (xorRange sys.numClauses (fun c => y c && sys.incidence c v)) && assign v) = false := by
      rw [xorRange_congr sys.numVars _ (fun _ => false)]
      · exact xorRange_const_false sys.numVars
      · intro v hv
        have hNot := hEvenVar v hv
        cases hVal : xorRange sys.numClauses (fun c => y c && sys.incidence c v) with
        | false => rfl
        | true => rw [hVal] at hNot; cases hNot
    rw [hSwap, hZeroLhs] at hLhsEqRhs
    rw [← hLhsEqRhs] at hOddRhs
    cases hOddRhs

theorem tseitin_odd_charge_graph_unsat_for_all_graphs
    (G : IndexedGraph) (charge : Nat → Bool)
    (hValid : graphEndpointsInRange G = true)
    (hOdd : xorRange G.numVerts charge = true) :
    ∀ edgeAssign : Nat → Bool, satisfiesXorSystem (tseitinXorSystem G charge) edgeAssign = false := by
  refine cohomological_h1_parity_obstruction_unsat (tseitinXorSystem G charge) (fun _ => true) ?_
  unfold isCohomologicalH1Witness tseitinXorSystem
  have hEnds := (allRange_true_iff G.numEdges _).mp hValid
  have hAllE :
      allRange G.numEdges (fun e =>
        !(xorRange G.numVerts (fun v => true && xor (G.endpointA e == v) (G.endpointB e == v)))) = true := by
    refine (allRange_true_iff G.numEdges _).mpr (fun e he => ?_)
    have ⟨hA, hB⟩ := (Bool.and_eq_true _ _).mp (hEnds e he)
    have haLt : G.endpointA e < G.numVerts := of_decide_eq_true hA
    have hbLt : G.endpointB e < G.numVerts := of_decide_eq_true hB
    have hSimp :
        xorRange G.numVerts (fun v => true && xor (G.endpointA e == v) (G.endpointB e == v)) =
          xor (xorRange G.numVerts (fun v => G.endpointA e == v))
              (xorRange G.numVerts (fun v => G.endpointB e == v)) := by
      simpa [Bool.true_and] using
        xorRange_xor_distrib G.numVerts (fun v => G.endpointA e == v) (fun v => G.endpointB e == v)
    rw [hSimp, xorRange_indicator_lt G.numVerts _ haLt, xorRange_indicator_lt G.numVerts _ hbLt]
    rfl
  have hRhs : xorRange G.numVerts (fun v => true && charge v) = true := by
    simpa [Bool.true_and] using hOdd
  rw [hAllE, hRhs]
  rfl

theorem tseitin_triangle_minimal_unsat_and_single_vertex_gluing :
    (∀ a, satisfiesXorSystem (tseitinXorSystem triangleGraphK3 oddTriangleCharge) a = false) ∧
    (∃ a0, satisfiesXorSystem (dropSingleClause (tseitinXorSystem triangleGraphK3 oddTriangleCharge) 0) a0 = true) ∧
    (∃ a1, satisfiesXorSystem (dropSingleClause (tseitinXorSystem triangleGraphK3 oddTriangleCharge) 1) a1 = true) ∧
    (∃ a2, satisfiesXorSystem (dropSingleClause (tseitinXorSystem triangleGraphK3 oddTriangleCharge) 2) a2 = true) := by
  refine ⟨?_,
    ⟨fun _ => false, by decide⟩,
    ⟨fun e => e == 0, by decide⟩,
    ⟨fun e => e == 2, by decide⟩⟩
  exact tseitin_odd_charge_graph_unsat_for_all_graphs triangleGraphK3 oddTriangleCharge (by decide) (by decide)

theorem mermin_peres_magic_square_contextuality_h1_obstruction :
    isCohomologicalH1Witness merminPeresSystem allClausesWitness = true ∧
    (∀ assign : Nat → Bool, satisfiesXorSystem merminPeresSystem assign = false) := by
  have hW : isCohomologicalH1Witness merminPeresSystem allClausesWitness = true := by decide
  exact ⟨hW, cohomological_h1_parity_obstruction_unsat merminPeresSystem allClausesWitness hW⟩

theorem mermin_peres_all_six_five_context_subpresheaves_glue :
    (∃ a0, satisfiesXorSystem (dropSingleClause merminPeresSystem 0) a0 = true) ∧
    (∃ a1, satisfiesXorSystem (dropSingleClause merminPeresSystem 1) a1 = true) ∧
    (∃ a2, satisfiesXorSystem (dropSingleClause merminPeresSystem 2) a2 = true) ∧
    (∃ a3, satisfiesXorSystem (dropSingleClause merminPeresSystem 3) a3 = true) ∧
    (∃ a4, satisfiesXorSystem (dropSingleClause merminPeresSystem 4) a4 = true) ∧
    (∃ a5, satisfiesXorSystem (dropSingleClause merminPeresSystem 5) a5 = true) :=
  ⟨⟨fun v => v == 2, by decide⟩,
   ⟨fun v => v == 5, by decide⟩,
   ⟨fun v => v == 8, by decide⟩,
   ⟨fun v => (v == 0) || (v == 2), by decide⟩,
   ⟨fun v => (v == 1) || (v == 2), by decide⟩,
   ⟨fun _ => false, by decide⟩⟩

theorem mutant_overclaimed_s3_reaches_clean_5_rejected :
    ∀ ops : List PebbleOp, replayLinear 3 [] ops ≠ some [5] := by
  intro ops hRep
  have hLe := bennett_clean_singleton_capacity_upper_bound 3 ops 5 hRep
  omega

theorem mutant_even_charge_tseitin_false_obstruction_rejected :
    xorRange triangleGraphK3.numVerts evenTriangleCharge = false ∧
    (∃ edgeAssign : Nat → Bool,
      satisfiesXorSystem (tseitinXorSystem triangleGraphK3 evenTriangleCharge) edgeAssign = true) :=
  ⟨by decide, ⟨fun e => e == 0, by decide⟩⟩

end PebblingAndTseitinH1
