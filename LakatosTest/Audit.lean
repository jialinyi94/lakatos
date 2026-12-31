import Lean
import LakatosTest.Budget
import LakatosTest.FivePairs
import LakatosTest.Interactive

/- The fixed acceptance list, run by check.sh. A missing theorem or an axiom
   outside Lean's standard three is an error. -/
open Lean Elab Command

run_cmd
  for name in [
      ``LakatosTest.FivePairs.counts,
      ``LakatosTest.FivePairs.fixedValid,
      ``LakatosTest.FivePairs.supported,
      ``LakatosTest.FivePairs.insufficient,
      ``LakatosTest.FivePairs.identicalOutput,
      ``LakatosTest.FivePairs.selectedFails,
      ``LakatosTest.FivePairs.incompleteFails,
      ``LakatosTest.FivePairs.changedReportFails,
      ``LakatosTest.Interactive.guardedValid,
      ``LakatosTest.Interactive.leakFails,
      ``LakatosTest.Interactive.resetFails,
      ``LakatosTest.paired_errors,
      ``LakatosTest.paired_tight,
      ``LakatosTest.paired_safe,
      ``LakatosTest.paired_either,
      ``LakatosTest.eightTasks,
      ``LakatosTest.hundredTasks,
      ``LakatosTest.simultaneousImpliesSafe,
      ``LakatosTest.Interactive.singlePathOnly,
      ``LakatosTest.Interactive.fork,
      ``LakatosTest.Interactive.forkRisk,
      ``LakatosTest.Interactive.sixSimultaneous,
      ``LakatosTest.Interactive.bothValid,
      ``LakatosTest.Interactive.exactBranchCounts,
      ``LakatosTest.Interactive.tight,
      ``LakatosTest.Interactive.firstBit,
      ``Lakatos.replay_play,
      ``Lakatos.certified_play,
      ``Lakatos.check_iff,
      ``LakatosTest.Interactive.exampleReceipt,
      ``LakatosTest.Budget.refusesSecond,
      ``LakatosTest.Budget.forgedSecondFails,
      ``LakatosTest.Budget.closedAfterRefusal] do
    let axioms ← liftCoreM (collectAxioms name)
    for used in axioms do
      unless used ∈ [``propext, ``Quot.sound, ``Classical.choice] do
        throwError "{name} depends on the unexpected axiom {used}"
    logInfo m!"{name}: {axioms.toList}"

open Lakatos LakatosTest.Interactive in
example : replay bothSix.protocol sample = some [.miss, .bit true, .supported] := by decide

open Lakatos LakatosTest.Interactive in
#eval replay bothSix.protocol sample
