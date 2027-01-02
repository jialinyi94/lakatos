import LakatosExamples.ThresholdoutEnvironment
import LakatosExamples.SequentialEnvironments

/- Commands for the trusted host. An analyst can drive an existing game
over stdin with one JSON action per line, receiving only the replies. -/
open Lean LakatosRuntime LakatosExamples

private def send [ToJson Y] (y : Y) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (toJson y).compress
  out.flush

private def run {D Q I Y : Type} [MeasurableSpace D] [MeasurableSpace Q]
    [MeasurableSpace I] [MeasurableSpace Y]
    [ToJson Q] [FromJson Q] [DecidableEq Q] [ToJson I] [FromJson I] [DecidableEq I]
    [ToJson Y] [FromJson Y] [DecidableEq Y] (env : Env D Q I Y) (cmd : String) : IO Unit := do
  match cmd with
  | "create" => send (← env.create)
  | "replay" => send (← env.replay)
  | "run" =>
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let .ok q := Json.parse line >>= fromJson? (α := Q)
        | throw (IO.userError "Invalid action")
      send (← env.step q)
  | _ => throw (IO.userError "Choose create, run or replay")

def main (args : List String) : IO Unit := do
  match args with
  | ["rain", path, cmd] => run (rain path) cmd
  | ["response", path, cmd] => run (response path) cmd
  | ["thresholdout", path, cmd] => run (thresholdout path) cmd
  | ["ladder", path, cmd] => run (ladder path) cmd
  | ["disclosure", path, cmd] => run (disclosure path) cmd
  | ["bernoulli", path, cmd] => run (bernoulli path) cmd
  | ["mean", path, cmd] => run (meanTest path) cmd
  | ["catoni", path, cmd] => run (catoni path) cmd
  | ["forecast", path, cmd] => run (forecast path) cmd
  | ["paired", path, cmd] => run (paired path) cmd
  | ["alpha", path, cmd] => run (alpha path) cmd
  | _ => throw (IO.userError ("Usage: Demo.lean GAME FILE (create|run|replay)\n" ++
      "Games: rain, response, thresholdout, ladder, disclosure, bernoulli, mean, paired, forecast, catoni, alpha"))
