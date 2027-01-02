import LakatosExamples.ThresholdoutEnvironment
import LakatosExamples.Environments
import LakatosExamples.SequentialEnvironments
import LakatosTest.Fractions

namespace LakatosTest
open LakatosExamples

private def expect (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError "Unexpected runtime result")

private def rejects (msg : String) (op : IO α) : IO Unit := do
  try
    discard op
  catch err =>
    if err.toString.contains msg then return
    throw err
  throw (IO.userError s!"Expected {msg}")

private def rainChecks (dir : System.FilePath) : IO Unit := do
  let path := dir / "rain"
  let env := rain path
  expect ((← env.create) == .inl ())
  for q in [1, 2, 3] do
    expect ((← env.step q) == .inr false)
  -- Reopen with just the bundle and path. 107 extra hits failed, 108 pass.
  expect ((← (rain path).step 4) == .inr true)
  let expected := fun i : Fin 4 => (i.val + 1, ())
  expect ((← env.replayAgainst expected) == (← env.replay))
  rejects "Evidence mismatch" (env.replayAgainst (fun i : Fin 3 => (i.val + 1, ())))
  let original ← IO.FS.readFile path
  rejects "Study closed" (env.step 5)
  rejects "Unexpected study" (response path).replay
  expect ((← env.replay) == #[.inr false, .inr false, .inr false, .inr true])
  expect ((← IO.FS.readFile path) == original)
  -- Thresholds 0 and 1 both fail. Replay alone cannot distinguish the substitution.
  IO.FS.writeFile path (original.replace "\"action\":1" "\"action\":0")
  expect ((← env.replay) == #[.inr false, .inr false, .inr false, .inr true])
  rejects "Evidence mismatch" (env.replayAgainst expected)
  -- A different declaration cannot inherit a pass from the recorded model.
  IO.FS.writeFile path (original.replace "\"action\":4" "\"action\":3")
  rejects "Signal mismatch" env.replay
  rejects "Signal mismatch" (env.step 1)
  IO.FS.writeFile path (original.dropEnd 1).toString
  rejects "Incomplete ledger" env.replay

  let capped := rain (dir / "capped")
  discard capped.create
  for _ in [:5] do expect ((← capped.step 0) == .inr false)
  rejects "Study closed" (capped.step 4)

private def feedbackChecks (dir : System.FilePath) : IO Unit := do
  let coin := response (dir / "response")
  expect ((← coin.create) == false)
  let a ← coin.step false
  let b ← coin.step a
  let noDraw := { coin with input := fun _ => throw (IO.userError "Unexpected draw") }
  expect ((← noDraw.replay) == #[a, b])
  rejects "Study closed" (noDraw.step false)
  let data ← IO.FS.readFile coin.path
  let flip := fun s : String => ((s.replace "\"signal\":true" "\"signal\":null").replace
    "\"signal\":false" "\"signal\":true").replace "\"signal\":null" "\"signal\":false"
  IO.FS.writeFile coin.path (flip data)
  rejects "Signal mismatch" noDraw.replay

  let board := ladder (dir / "ladder")
  expect ((← board.create) == 102)
  for q in [:5] do discard (board.step q)
  expect ((← board.replay) == #[30, 26, 22, 20, 20])

  let reveal := { disclosure (dir / "disclosure") with input := fun _ => pure false }
  expect ((← reveal.create) == false)
  expect ((← reveal.step ()) == false)
  expect ((← (disclosure reveal.path).replay) == #[false])
  rejects "Study closed" (reveal.step ())

private def sequentialChecks (dir : System.FilePath) : IO Unit := do
  -- Freeze inputs only in these tests to check exact replies on known paths.
  let half := Fractions.half
  let full := Fractions.one
  let zero := Fractions.zero
  let parse := fun s => Lean.Json.parse s >>= Lean.fromJson? (α := Lakatos.Fraction)
  for s in ["[1,0]", "[-1,2]", "[3,2]", "[1,-2]", "0.5"] do
    expect ((parse s).isOk == false)
  expect ((parse "[2,4]").toOption == some half)

  let bits := { bernoulli (dir / "bernoulli") with input := fun i => pure (i == 0) }
  expect ((← bits.create) == 1)
  expect ((← bits.step half) == 3/2)
  expect ((← bits.step half) == 3/4)
  expect ((← bits.replay) == #[3/2, 3/4])

  let samples := { meanTest (dir / "mean") with
    input := fun _ => pure ⟨1/3, by norm_num⟩ }
  expect ((← samples.create) == 1)
  expect ((← samples.step full) == 2/3)
  expect ((← samples.replay) == #[2/3])

  let pairs := { paired (dir / "paired") with input := fun _ => pure true }
  expect ((← pairs.create) == 1)
  expect ((← pairs.step ((Fractions.most, half), full)) == 19/16)
  expect ((← pairs.step ((half, Fractions.most), half)) == 551/512)
  expect ((← pairs.replay) == #[19/16, 551/512])

private def confidenceChecks (dir : System.FilePath) : IO Unit := do
  let full := Fractions.one
  let zero := Fractions.zero
  -- The new reports use the same host, rational encoding and replay path.
  let bounds := { forecast (dir / "forecast") with input := fun _ => pure true }
  expect ((← bounds.create) == (0, 0, 0))
  let observed ← bounds.step (full, zero)
  expect (observed == (1, -28/3, 12))
  expect ((← (forecast bounds.path).replay) == #[observed])
  let tune := fun s => Lean.Json.parse s >>= Lean.fromJson? (α := Lakatos.Mechanisms.CatoniMean.Tuning)
  expect ((tune "[-1,1]").isOk == false)
  expect ((tune "[3,2]").isOk == true)
  let robust := { catoni (dir / "catoni") with input := fun _ => pure 3 }
  expect ((← robust.create) == (false, false))
  let question : Lakatos.Mechanisms.CatoniMean.Question := (⟨1, by decide⟩, 0, 6)
  for _ in [:2] do expect ((← robust.step question) == (false, false))
  expect ((← robust.step question) == (true, true))
  expect ((← (catoni robust.path).replay) == #[(false, false), (false, false), (true, true)])

private def budgetChecks (dir : System.FilePath) : IO Unit := do
  let full := Fractions.one
  let half := Fractions.half
  let zero := Fractions.zero
  let spend := { alpha (dir / "alpha") with input := fun _ => pure full }
  let part : Lakatos.Fraction := ⟨1/40, by norm_num⟩
  expect ((← spend.create) == (1/20, false))
  expect ((← spend.step (true, part)) == (1/40, true))
  expect ((← spend.step (true, half)) == (1/40, false))
  expect ((← spend.step (true, zero)) == (1/40, false))
  expect ((← spend.step (false, part)) == (0, false))
  expect ((← (alpha spend.path).replay) ==
    #[(1/40, true), (1/40, false), (1/40, false), (0, false)])
  let ledger ← IO.FS.readFile spend.path
  IO.FS.writeFile spend.path (ledger.replace "[[1,40],true]" "[[1,40],false]")
  rejects "Signal mismatch" spend.replay

private def thresholdChecks (dir : System.FilePath) : IO Unit := do
  -- On these questions the true table mean is 7/10. The first guess is
  -- exactly on the noisy boundary, so only rounds two and four spend budget.
  let study := thresholdout (dir / "thresholdout")
  let fixed := { study with input := fun i => pure <| match i with
    | 0 => (11, 0, 0, 0)
    | 1 => (0, -1, 11, 220)
    | 3 => (0, 0, -22, 0)
    | _ => (0, 0, 0, 0) }
  expect ((← fixed.create) == .inl ())
  expect ((← fixed.step (0, 3/4)) == .inr (3/4))
  expect ((← fixed.step (0, 3/4)) == .inr (71/100))
  expect ((← fixed.step (0, 3/5)) == .inr (3/5))
  expect ((← fixed.step (0, 0)) == .inr (17/25))
  expect ((← fixed.step (0, 0)) == .inl ())
  let reopened := { study with input := fun _ => throw (IO.userError "Unexpected draw") }
  expect ((← reopened.replay) ==
    #[.inr (3/4), .inr (71/100), .inr (3/5), .inr (17/25), .inl ()])
  rejects "Study closed" (reopened.step (0, 0))
  let record ← IO.FS.readFile study.path
  IO.FS.writeFile study.path (record.replace "[71,100]" "[7,10]")
  rejects "Signal mismatch" reopened.replay

  let live := thresholdout (dir / "live")
  discard live.create
  let y ← live.step (2, 1/2)
  expect (y.isRight && (← live.replay) == #[y])

/-- Test the outside of the proof boundary, including the on-disk encoding. -/
def checkRuntime : IO Unit := IO.FS.withTempDir fun dir => do
  rainChecks dir
  feedbackChecks dir
  sequentialChecks dir
  confidenceChecks dir
  budgetChecks dir
  thresholdChecks dir

end LakatosTest
