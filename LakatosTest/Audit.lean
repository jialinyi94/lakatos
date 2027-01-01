import Lean
import LakatosTest.ChooseTrial
import LakatosTest.Feedback
import LakatosTest.FivePairs
import LakatosTest.Holdout
import LakatosTest.Leakage
import LakatosTest.OneBit
import LakatosTest.Pitfalls
import LakatosTest.RandomizedResponse
import LakatosTest.Rows
import LakatosTest.Selection
import LakatosTest.Uncountable

/- The fixed acceptance list, run by check.sh. A missing theorem or an axiom
outside Lean's standard three is an error. -/
open Lean Elab Command

run_cmd
  let accepted := [
    ``Lakatos.ResearchGame.choices_measurable,
    ``Lakatos.ResearchGame.view_prefix,
    ``Lakatos.ResearchGame.view_restrict,
    ``Lakatos.ResearchGame.view_eq_signal,
    ``Lakatos.ResearchGame.choices_eq_action,
    ``Lakatos.ResearchGame.equations,
    ``Lakatos.ResearchGame.unique,
    ``Lakatos.ResearchGame.view_adapted,
    ``Lakatos.ResearchGame.view_measurable,
    ``Lakatos.ResearchGame.view_self_adapted,
    ``Lakatos.ResearchGame.action_adapted,
    ``Lakatos.ResearchGame.info_minimal,
    ``Lakatos.ResearchGame.info_le,
    ``Lakatos.ResearchGame.info_with_actions,
    ``Lakatos.ResearchGame.along_measurable,
    ``Lakatos.ResearchGame.coupling,
    ``Lakatos.ResearchGame.info_coarsen_le,
    ``Lakatos.ResearchGame.transfer,
    ``Lakatos.Sequential.Safe.wealth,
    ``Lakatos.Sequential.Safe.choose,
    ``Lakatos.Sequential.ville,
    ``Lakatos.Sequential.all_analysts,
    ``Lakatos.Selection.selectionRisk_eq_choiceValue,
    ``Lakatos.Selection.choiceValue_mono,
    ``Lakatos.Selection.selectionRisk_mono,
    ``Lakatos.Selection.le_selectionRisk,
    ``Lakatos.Selection.selectionRisk_le_union,
    ``Lakatos.Selection.any_report,
    ``Lakatos.Selection.choiceValue_coarsen,
    ``Lakatos.Selection.selectionRisk_coarsen,
    ``Lakatos.Selection.choiceValue_eq,
    ``Lakatos.Selection.choiceValue_bot,
    ``Lakatos.Selection.choiceValue_visible,
    ``Lakatos.Selection.choiceValue_table,
    ``Lakatos.Selection.selectionRisk_eq,
    ``Lakatos.Selection.selectionRisk_bot,
    ``Lakatos.Selection.selectionRisk_visible,
    ``Lakatos.Selection.selectionRisk_table,
    ``Lakatos.Leakage.one_le_leakage,
    ``Lakatos.Leakage.leakage_indep,
    ``Lakatos.Leakage.leakage_le_card,
    ``Lakatos.Leakage.leakage_visible,
    ``Lakatos.Leakage.leakage_process,
    ``Lakatos.Leakage.selectionRisk_le_leakage,
    ``Lakatos.Leakage.selectionRisk_le_card,
    ``Lakatos.Leakage.leakage_pair,
    ``Lakatos.Leakage.leakage_view,
    ``Lakatos.Leakage.leakage_fresh,
    ``Lakatos.Mechanisms.respond_le,
    ``Lakatos.Mechanisms.leakage_respond,
    ``Lakatos.Mechanisms.respond_view,
    ``Lakatos.Mechanisms.Holdout.any_le,
    ``Lakatos.Mechanisms.Holdout.first_le,
    ``Lakatos.Mechanisms.Holdout.any_le_pow,
    ``Lakatos.Mechanisms.Holdout.claim_le,
    ``Lakatos.Mechanisms.Holdout.reported_le,
    ``Lakatos.Mechanisms.Holdout.passed_card,
    ``LakatosTest.ChooseTrial.runs,
    ``LakatosTest.ChooseTrial.adapts,
    ``LakatosTest.ChooseTrial.leaky_info,
    ``LakatosTest.FivePairs.agreement_one,
    ``LakatosTest.FivePairs.fixed_one,
    ``LakatosTest.FivePairs.chosen_two,
    ``LakatosTest.FivePairs.level,
    ``LakatosTest.OneBit.hidden,
    ``LakatosTest.OneBit.disclosed,
    ``LakatosTest.OneBit.same_counts,
    ``LakatosTest.Uncountable.fixed_safe,
    ``LakatosTest.Uncountable.chosen_unsafe,
    ``LakatosTest.Uncountable.chosen_crosses,
    ``LakatosTest.Rows.rows_safe,
    ``LakatosTest.Rows.halving_budget,
    ``LakatosTest.Rows.rows_halving,
    ``LakatosTest.Rows.halving_example,
    ``LakatosTest.Pitfalls.leaked,
    ``LakatosTest.Pitfalls.not_leaked,
    ``LakatosTest.Pitfalls.echoed,
    ``LakatosTest.Pitfalls.echo_mean,
    ``LakatosTest.Pitfalls.backdated,
    ``LakatosTest.Pitfalls.overspent,
    ``LakatosTest.Selection.from_view,
    ``LakatosTest.Selection.archive,
    ``LakatosTest.Selection.one_report,
    ``LakatosTest.Selection.two_reports,
    ``LakatosTest.Feedback.both_fair,
    ``LakatosTest.Feedback.risk_none,
    ``LakatosTest.Feedback.risk_half,
    ``LakatosTest.Feedback.risk_even,
    ``LakatosTest.Feedback.choosing_matters,
    ``LakatosTest.Feedback.limit,
    ``LakatosTest.Feedback.worth,
    ``LakatosTest.Leakage.binary,
    ``LakatosTest.Leakage.bound_and_risk,
    ``LakatosTest.Leakage.reread,
    ``LakatosTest.RandomizedResponse.together,
    ``LakatosTest.RandomizedResponse.two_rounds,
    ``LakatosTest.Holdout.first_exact,
    ``LakatosTest.Holdout.later_costs,
    ``LakatosTest.Holdout.peeking,
    ``LakatosTest.Holdout.counts]
  for name in accepted do
    for used in (← liftCoreM (collectAxioms name)) do
      unless used ∈ [``propext, ``Quot.sound, ``Classical.choice] do
        throwError "{name} depends on the unexpected axiom {used}"
  logInfo m!"Audited {accepted.length} theorems."
