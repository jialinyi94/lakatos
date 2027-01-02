import LakatosExamples.Monitoring.Forecast
import LakatosExamples.Monitoring.Sensor
import LakatosExamples.Monitoring.Validity

/- Trusted local reproduction of both synthetic records. Each mode can run in
a separate process. The review never draws an input or opens a file for writing. -/
open LakatosExamples LakatosRuntime Monitoring Lean

private def reproduce {D Q I Y : Type} [MeasurableSpace D] [MeasurableSpace Q]
    [MeasurableSpace I] [MeasurableSpace Y]
    [ToJson Q] [FromJson Q] [DecidableEq Q] [ToJson I] [FromJson I] [DecidableEq I]
    [ToJson Y] [FromJson Y] [DecidableEq Y]
    (env : Env D Q I Y) {n : ℕ} (record : Fin n → Q × I) (create : Bool) : IO Unit := do
  let study := { env with
    bundle := "monitoring-synthetic/v1/" ++ env.bundle
    input := fun i => do
      if h : i < n then return (record ⟨i, h⟩).2
      throw (IO.userError "No further observations") }
  if create then
    discard study.create
    for i in List.finRange n do discard <| study.step (record i).1
  let replies ← study.replayAgainst record
  IO.println s!"{study.bundle}  n={replies.size}  last={(toJson replies.back?).compress}"

def main (args : List String) : IO Unit := do
  let [op, dir] := args | throw (IO.userError "Use create DIR or verify DIR")
  unless op == "create" || op == "verify" do throw (IO.userError "Unknown operation")
  let root : System.FilePath := dir
  if op == "create" then IO.FS.createDirAll root
  reproduce (forecast (root / "forecast.jsonl")) (Forecast.record 40) (op == "create")
  reproduce (catoni (root / "sensor.jsonl")) Sensor.record (op == "create")
