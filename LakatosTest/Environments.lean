import LakatosRuntime
import LakatosTest.Rain
import LakatosTest.RandomizedResponse

/- Both environments use the same local host. The identifiers name fixed
synthetic data and rules defined in this module and its imports. -/
namespace LakatosTest
open LakatosRuntime Lean

-- Encode the empty initial signal as null and each later reply as a JSON boolean.
scoped instance : ToJson (Unit ⊕ Bool) :=
  ⟨fun y => toJson (y.elim (fun _ => none) some)⟩

scoped instance : FromJson (Unit ⊕ Bool) :=
  ⟨fun j => (fromJson? (α := Option Bool) j).map (fun b => b.elim (.inl ()) .inr)⟩

/-- Rain and dry cases in five feature bins. Thresholds 0 through 4 give
770, 812, 857, 877 and 878 correct predictions, respectively. -/
def Rain.table (i : Fin 1100) : Rain.Row :=
  if i.val < 82 then (0, decide (i.val < 62))
  else if i.val < 187 then (1, decide (i.val < 157))
  else if i.val < 287 then (2, decide (i.val < 247))
  else if i.val < 388 then (3, decide (i.val < 338))
  else (4, decide (i.val < 470))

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
def response (path : System.FilePath) : Env ChooseTrial.World Bool Bool Bool where
  path := path
  bundle := "two-trials/v1"
  initial := (true, false)
  rule := RandomizedResponse.rule
  input _ := do
    let bytes ← IO.getRandomBytes 1
    return bytes[0]! < 192
  closed ys := ys.size >= 2

end LakatosTest
