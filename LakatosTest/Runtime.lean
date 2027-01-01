import LakatosTest.Environments

namespace LakatosTest

private def expect (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError "Unexpected runtime result")

private def rejects (msg : String) (op : IO α) : IO Unit := do
  try
    discard op
  catch err =>
    if err.toString.contains msg then return
    throw err
  throw (IO.userError s!"Expected {msg}")

/-- Exercise two protocols through the same file-backed interface. -/
def checkRuntime : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "rain"
  let env := rain path
  expect ((← env.create) == .inl ())
  for q in [1, 2, 3] do
    expect ((← env.step q) == .inr false)
  -- Reopen with just the bundle and path. 107 extra hits failed, 108 pass.
  expect ((← (rain path).step 4) == .inr true)
  let original ← IO.FS.readFile path
  rejects "Study closed" (env.step 5)
  rejects "Unexpected study" (response path).replay
  expect ((← env.replay) == #[.inr false, .inr false, .inr false, .inr true])
  expect ((← IO.FS.readFile path) == original)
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

end LakatosTest
