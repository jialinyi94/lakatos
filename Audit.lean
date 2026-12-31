import Lean
import Lakatos.Interactive

/- The fixed acceptance list, run by check.sh. A missing theorem or an axiom
   outside Lean's standard three is an error. -/
open Lean Elab Command

run_cmd
  for name in [
      ``Lakatos.FivePairs.counts,
      ``Lakatos.FivePairs.fixedValid,
      ``Lakatos.FivePairs.supported,
      ``Lakatos.FivePairs.insufficient,
      ``Lakatos.FivePairs.identicalOutput,
      ``Lakatos.FivePairs.selectedFails,
      ``Lakatos.FivePairs.incompleteFails,
      ``Lakatos.FivePairs.changedReportFails,
      ``Lakatos.Interactive.guardedValid,
      ``Lakatos.Interactive.leakFails,
      ``Lakatos.Interactive.resetFails,
      ``Lakatos.Interactive.simultaneousImpliesSafe,
      ``Lakatos.Interactive.singlePathOnly,
      ``Lakatos.Interactive.fork,
      ``Lakatos.Interactive.forkRisk,
      ``Lakatos.Interactive.sixSimultaneous,
      ``Lakatos.Interactive.bothValid,
      ``Lakatos.Interactive.exactBranchCounts,
      ``Lakatos.Interactive.tight,
      ``Lakatos.Interactive.firstBit,
      ``Lakatos.Interactive.replayPlay,
      ``Lakatos.Interactive.certifyPlay,
      ``Lakatos.Interactive.check_iff,
      ``Lakatos.Interactive.exampleReceipt] do
    let axioms ← liftCoreM (collectAxioms name)
    for used in axioms do
      unless used ∈ [``propext, ``Quot.sound, ``Classical.choice] do
        throwError "{name} depends on the unexpected axiom {used}"
    logInfo m!"{name}: {axioms.toList}"

open Lakatos.Interactive in
example : replay bothSix sample = some [.miss, .bit true, .supported] := by decide

#eval Lakatos.Interactive.replay Lakatos.Interactive.bothSix Lakatos.Interactive.sample
