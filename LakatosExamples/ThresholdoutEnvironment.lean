import LakatosRuntime.Thresholdout
import LakatosExamples.Environments

namespace LakatosExamples
open Lakatos.Mechanisms.Thresholdout LakatosRuntime

/-- A threshold predicts rain in feature bins below it. Submit the threshold
and a guess at its accuracy. The noise grid is one hit in 1100 rows. -/
def thresholdout (path : System.FilePath) : Env Rain.U (ℕ × ℚ) Packet Reply where
  path := path
  bundle := "rain-thresholdout/v1"
  initial := Rain.table
  rule := rule (fun a => Rain.hit a.1.1 a.2) Prod.snd (1/25) 2 (1/1100)
  input := LakatosRuntime.Thresholdout.input 248
  closed ys := ys.contains (.inl ())

end LakatosExamples
