import Lakatos.Coarsen
import Lean.Data.Json

/- An optional local host. Only the host opens the file or supplies private
inputs. Give an analyst access to the step operation alone. -/
namespace LakatosRuntime
open Lean Lakatos

/-- The host selects an immutable bundle of rule, parameters and initial data.
A different bundle must have a different identifier. -/
structure Env (D Q I Y : Type) [MeasurableSpace D] [MeasurableSpace Q]
    [MeasurableSpace I] [MeasurableSpace Y] where
  path : System.FilePath
  bundle : String
  initial : D
  rule : ResearchGame D (Q × I) Y
  input : Nat → IO I
  /-- A public stopping rule on the replies after signal zero. -/
  closed : Array Y → Bool := fun _ => false

private structure Entry (Q I Y : Type) where
  round : Nat
  action : Q
  input : I
  signal : Y
  deriving ToJson, FromJson, DecidableEq

private def parse {α : Type} [FromJson α] (s : String) : IO α :=
  match Json.parse s >>= fromJson? with
  | .ok a => pure a
  | .error _ => throw (IO.userError "Invalid ledger entry")

/-- Check the actual serialized value, including its trip through text. -/
private def encode {α : Type} [ToJson α] [FromJson α] [DecidableEq α] (a : α) : IO String := do
  let s := (toJson a).compress
  unless (← parse s) = a do throw (IO.userError "Lossy ledger encoding")
  return s

namespace Env
variable {D Q I Y : Type} [MeasurableSpace D] [MeasurableSpace Q]
  [MeasurableSpace I] [MeasurableSpace Y] (env : Env D Q I Y)

/-- The last signal of a finite prefix. The empty prefix gives signal zero. -/
private def answer (history : Array (Q × I)) : Y :=
  env.rule.along (env.initial, fun i : Fin history.size => history[i]) (Fin.last history.size)

variable [ToJson Y] [FromJson Y] [DecidableEq Y]

private def header : IO String :=
  encode ("lakatos/1", env.bundle, env.answer #[])

/-- Create a new private ledger. Refuse to overwrite an existing study. -/
def create : IO Y := do
  let line ← env.header
  IO.FS.withFile env.path .writeNew fun file => do
    IO.setAccessRights env.path { user := { read := true, write := true } }
    file.putStrLn line
    file.flush
  return env.answer #[]

variable [ToJson Q] [FromJson Q] [DecidableEq Q] [ToJson I] [FromJson I] [DecidableEq I]

/-- Recompute every signal from actions and inputs. Stored replies are
compared with the result and never used to generate later signals. -/
private def read (file : IO.FS.Handle) : IO (Array (Q × I) × Array Y) := do
  let data ← file.readToEnd
  unless data.endsWith "\n" do throw (IO.userError "Incomplete ledger")
  let header :: lines := data.splitOn "\n" | throw (IO.userError "Missing header")
  unless header = (← env.header) do throw (IO.userError "Unexpected study or initial signal")
  let mut history := #[]
  let mut replies := #[]
  for line in lines.dropLast do
    let entry : Entry Q I Y ← parse line
    unless entry.round = history.size ∧ (toJson entry).compress = line do
      throw (IO.userError "Unexpected record or round")
    if env.closed replies then throw (IO.userError "Record after closure")
    history := history.push (entry.action, entry.input)
    let y := env.answer history
    unless entry.signal = y do throw (IO.userError "Signal mismatch")
    replies := replies.push y
  return (history, replies)

private def load : IO (Array (Q × I) × Array Y) :=
  IO.FS.withFile env.path .read fun file => do
    file.lock (exclusive := false)
    try env.read file
    finally file.unlock

/-- Replay the completed steps without drawing inputs. -/
def replay : IO (Array Y) := return (← env.load).2

/-- Compare the entire recorded run with the evidence used by a result proof.
For an authorized reviewer only. Two different inputs may give the same reply. -/
def replayAgainst {n : ℕ} (record : Fin n → Q × I) : IO (Array Y) := do
  let (history, replies) ← env.load
  unless history.toList = List.ofFn record do throw (IO.userError "Evidence mismatch")
  return replies

/-- Serialize local writers. A call either fails or returns its signal only
after the record has been appended and flushed to the OS. -/
def step (action : Q) : IO Y :=
  IO.FS.withFile env.path .readWrite fun file => do
    file.lock
    try
      let (history, replies) ← env.read file
      if env.closed replies then throw (IO.userError "Study closed")
      let input ← env.input history.size
      let signal := env.answer (history.push (action, input))
      let line ← encode (Entry.mk history.size action input signal)
      file.putStrLn line
      file.flush
      return signal
    finally file.unlock

end Env
end LakatosRuntime
