module
public import Solution
public import Lean.Util.CollectAxioms

@[expose] public section

#print axioms FermatRank.theorem_1_prime_rank_spectrum
#print axioms FermatRank.theorem_2_bit_cell_phase_transition
#print axioms FermatRank.theorem_3_simultaneous_prediction_and_restart

open Lean Elab Command in
run_cmd do
  for root in #[`FermatRank.theorem_1_prime_rank_spectrum,
      `FermatRank.theorem_2_bit_cell_phase_transition,
      `FermatRank.theorem_3_simultaneous_prediction_and_restart] do
    let declaration ← liftCoreM <| getConstInfo root
    for used in declaration.type.getUsedConstants do
      if used.toString.startsWith (root.toString ++ "._proof_") then
        throwError m!"Generated index proof {used} in compared type {root}"
    let deps ← liftCoreM root.transitivelyUsedConstants
    if deps.contains `Lean.ofReduceBool then
      throwError m!"Forbidden proof dependency Lean.ofReduceBool in {root}"
