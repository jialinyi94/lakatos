import Lean
import Lakatos.Examples.FivePairs
import Lakatos.Examples.Interactive
import Lakatos.Examples.PairedComparison

/- The fixed acceptance list, run by check.sh. A missing theorem or an axiom
   outside Lean's standard three is an error. -/
open Lean Elab Command

run_cmd
  for name in [
      ``Lakatos.Examples.FivePairs.counts,
      ``Lakatos.Examples.FivePairs.fixedValid,
      ``Lakatos.Examples.FivePairs.supported,
      ``Lakatos.Examples.FivePairs.insufficient,
      ``Lakatos.Examples.FivePairs.identicalOutput,
      ``Lakatos.Examples.FivePairs.selectedFails,
      ``Lakatos.Examples.FivePairs.incompleteFails,
      ``Lakatos.Examples.FivePairs.changedReportFails,
      ``Lakatos.Examples.Interactive.guardedValid,
      ``Lakatos.Examples.Interactive.leakFails,
      ``Lakatos.Examples.Interactive.resetFails,
      ``Lakatos.Methods.paired_errors,
      ``Lakatos.Methods.paired_tight,
      ``Lakatos.Methods.paired_safe,
      ``Lakatos.Methods.paired_either,
      ``Lakatos.Examples.PairedComparison.eightTasks,
      ``Lakatos.Examples.PairedComparison.hundredTasks,
      ``Lakatos.Methods.simultaneousImpliesSafe,
      ``Lakatos.Examples.Interactive.singlePathOnly,
      ``Lakatos.Examples.Interactive.fork,
      ``Lakatos.Examples.Interactive.forkRisk,
      ``Lakatos.Examples.Interactive.sixSimultaneous,
      ``Lakatos.Examples.Interactive.bothValid,
      ``Lakatos.Examples.Interactive.exactBranchCounts,
      ``Lakatos.Examples.Interactive.tight,
      ``Lakatos.Examples.Interactive.firstBit,
      ``Lakatos.Methods.replayPlay,
      ``Lakatos.Methods.certifyPlay,
      ``Lakatos.Methods.check_iff,
      ``Lakatos.Examples.Interactive.exampleReceipt] do
    let axioms ← liftCoreM (collectAxioms name)
    for used in axioms do
      unless used ∈ [``propext, ``Quot.sound, ``Classical.choice] do
        throwError "{name} depends on the unexpected axiom {used}"
    logInfo m!"{name}: {axioms.toList}"

open Lakatos.Methods Lakatos.Examples.Interactive in
example : replay bothSix sample = some [.miss, .bit true, .supported] := by decide

open Lakatos.Methods Lakatos.Examples.Interactive in
#eval replay bothSix sample
