import LakatosExamples.Encoding
import Lakatos.Mechanisms.Disclosure
import Lakatos.Mechanisms.Ladder
import LakatosExamples.Fixtures
import LakatosRuntime
import LakatosExamples.Rain.Model

/- These environments use the same local host. The identifiers name fixed
synthetic data and rules defined in this module and its imports. -/
namespace LakatosExamples
open LakatosRuntime Lean

/-- The rule in Rain.project_valid with no initial side information. -/
def rain (path : System.FilePath) : Env (Unit × Rain.U) ℕ Unit (Unit ⊕ Bool) where
  path := path
  bundle := "rain-five-bins/v1"
  initial := ((), Rain.table)
  rule := Lakatos.Mechanisms.Holdout.rule 5 1 Rain.test_measurable
  input _ := pure ()
  closed ys := ys.size >= 5 || ys.contains (.inr true)

/-- The four submissions in the README, including the initial signal.
This checks the synthetic data and rule independently of the host's I/O. -/
theorem Rain.result :
    List.ofFn ((rain "").rule.along (n := 4) ((rain "").initial, fun i => (i.val + 1, ()))) =
      [.inl (), .inr false, .inr false, .inr false, .inr true] := by
  decide +kernel

/-- The rule in RandomizedResponse.two_rounds. A uniform byte keeps the
answer with probability 192/256. Only the host supplies and records the resulting bit. -/
def response (path : System.FilePath) : Env Trials.World Bool Bool Bool where
  path := path
  bundle := "two-trials/v1"
  initial := (true, false)
  rule := Trials.rule
  input _ := do
    let bytes ← IO.getRandomBytes 1
    return bytes[0]! < 192
  closed ys := ys.size >= 2

/-- The same rain table, scored by mistakes on a grid of hundredths. -/
def ladder (path : System.FilePath) : Env Rain.U ℕ Unit ℕ where
  path := path
  bundle := "rain-board/v1"
  initial := Rain.table
  rule := Lakatos.Mechanisms.Ladder.rule
    (loss := fun a : ℕ × Rain.Row => 1 - Rain.hit a.1 a.2) (1/100)
    (measurable_of_countable _)
  input _ := pure ()

/-- One disclosure in world 1 of the 32-world example. The fact is true
and the world is in the risk set. Reject byte 255 for five equal classes. -/
def disclosure (path : System.FilePath) : Env Disclosure.World Unit Bool Bool where
  path := path
  bundle := "parity-one/v1"
  initial := 1
  rule := by
    letI : DecidablePred (· ∈ Disclosure.risky) := by unfold Disclosure.risky; infer_instance
    exact Lakatos.Mechanisms.Disclosure.rule Disclosure.odd_measurable Disclosure.risky_measurable
  input _ := do
    repeat
      let bytes ← IO.getRandomBytes 1
      let b := bytes[0]!
      if b < 255 then return b % 5 != 0
    throw (IO.userError "No disclosure coin")
  closed ys := !ys.isEmpty

end LakatosExamples
