import LakatosExamples.SequentialEnvironments

/- A sensor reports signed errors. The experiment asks whether their common
conditional mean is above zero and below six, with error probability at most 2%. -/
namespace Monitoring.Sensor
open LakatosExamples Lakatos.Mechanisms.CatoniMean

def observations : Fin 4 → ℚ := ![3, 2, 4, 3]
def question : Question := (⟨1, by decide⟩, 0, 6)
def record (i : Fin 4) := (question, observations i)
def replies := (catoni "").rule.along ((), record)

theorem result : replies = ![(false, false), (false, false), (false, false),
    (true, true), (true, true)] := by decide +kernel

end Monitoring.Sensor
