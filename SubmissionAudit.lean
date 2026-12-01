module
public import Solution
public import Lean.Util.CollectAxioms
@[expose] public section

#print axioms FermatRank.fermatStep_and_prefixCutoff_iff
#print axioms FermatRank.bitCellMissProb_asymptotic
#print axioms FermatRank.bitCellPostWindowExcess_asymptotic

open Lean Elab Command in
run_cmd do
  for root in #[`FermatRank.fermatStep_and_prefixCutoff_iff,
      `FermatRank.bitCellMissProb_asymptotic,
      `FermatRank.bitCellPostWindowExcess_asymptotic] do
    let declaration ← liftCoreM <| getConstInfo root
    for used in declaration.type.getUsedConstants do
      if used.toString.startsWith (root.toString ++ "._proof_") then
        throwError m!"Generated index proof {used} in compared type {root}"
    let deps ← liftCoreM root.transitivelyUsedConstants
    if deps.contains `Lean.ofReduceBool then
      throwError m!"Forbidden proof dependency Lean.ofReduceBool in {root}"
