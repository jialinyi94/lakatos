import Lean
import LakatosTest.ChooseTrial
import LakatosTest.FivePairs
import LakatosTest.OneBit
import LakatosTest.Pitfalls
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
    ``LakatosTest.Selection.two_reports]
  for name in accepted do
    for used in (← liftCoreM (collectAxioms name)) do
      unless used ∈ [``propext, ``Quot.sound, ``Classical.choice] do
        throwError "{name} depends on the unexpected axiom {used}"
  logInfo m!"Audited {accepted.length} theorems."
