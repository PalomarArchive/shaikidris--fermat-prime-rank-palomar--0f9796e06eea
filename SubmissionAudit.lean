module
public import Solution
public import Lean.Util.CollectAxioms
@[expose] public section

#print axioms FermatRank.fermatStep_and_prefixCutoff_iff
#print axioms FermatRank.cohort_symmDiff_card_le
#print axioms FermatRank.theta_sub_id_isBigO_div_log_pow
#print axioms FermatRank.logIntegral_eq_div_add_integral
#print axioms FermatRank.abs_vEll_sub_le

open Lean Elab Command in
run_cmd do
  for root in #[`FermatRank.fermatStep_and_prefixCutoff_iff,
      `FermatRank.cohort_symmDiff_card_le,
      `FermatRank.theta_sub_id_isBigO_div_log_pow,
      `FermatRank.logIntegral_eq_div_add_integral,
      `FermatRank.abs_vEll_sub_le] do
    let declaration ← liftCoreM <| getConstInfo root
    for used in declaration.type.getUsedConstants do
      if used.toString.startsWith (root.toString ++ "._proof_") then
        throwError m!"Generated index proof {used} in compared type {root}"
    let deps ← liftCoreM root.transitivelyUsedConstants
    if deps.contains `Lean.ofReduceBool then
      throwError m!"Forbidden proof dependency Lean.ofReduceBool in {root}"
