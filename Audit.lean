/-
Compile-Time & `#eval` Axiom Audit (`Audit.lean`) for `formal_pebbling_and_tseitin_h1`.
Palomar v0.4 `module` header compatible; enforces choice-free pure-`Init` foundations
(`permittedAxioms = [propext, Quot.sound]`, `0 sorryAx`, `0 Classical.choice`, `0 native_decide`).
-/
module

import all Solution
public meta import Lean

@[expose] public section

open Lean

def expectedTheorems : List Name :=
  [ `PebblingAndTseitinH1.bennett_li_vitanyi_dirty_capacity_upper_bound
  , `PebblingAndTseitinH1.bennett_clean_singleton_capacity_upper_bound
  , `PebblingAndTseitinH1.dirty_capacity_sharp_S1_S2_S3_S4
  , `PebblingAndTseitinH1.clean_capacity_sharp_and_knuth_levine_25_beats_27
  , `PebblingAndTseitinH1.reversible_trace_adjoint_roundtrip_to_empty
  , `PebblingAndTseitinH1.cohomological_h1_parity_obstruction_unsat
  , `PebblingAndTseitinH1.tseitin_odd_charge_graph_unsat_for_all_graphs
  , `PebblingAndTseitinH1.tseitin_triangle_minimal_unsat_and_single_vertex_gluing
  , `PebblingAndTseitinH1.mermin_peres_magic_square_contextuality_h1_obstruction
  , `PebblingAndTseitinH1.mermin_peres_all_six_five_context_subpresheaves_glue
  , `PebblingAndTseitinH1.mutant_overclaimed_s3_reaches_clean_5_rejected
  , `PebblingAndTseitinH1.mutant_even_charge_tseitin_false_obstruction_rejected
  ]

def permittedAxioms : List Name :=
  [`propext, `Quot.sound]

#eval show MetaM Unit from do
  let env := (← getEnv).setExporting false
  for thm in expectedTheorems do
    let some ci := env.find? thm
      | throwError s!"Missing theorem in Solution: {thm}"
    let axs ← collectAxioms thm
    for ax in axs do
      if !permittedAxioms.contains ax then
        throwError s!"Forbidden axiom {ax} in {thm}"
    match ci with
    | ConstantInfo.thmInfo _ => pure ()
    | _ => throwError s!"Declaration {thm} is not a theorem!"
  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} PebblingAndTseitinH1 theorems verified over choice-free pure Init Lean 4.36.0 foundations (0 sorry, 0 Classical.choice, 0 native_decide)."
