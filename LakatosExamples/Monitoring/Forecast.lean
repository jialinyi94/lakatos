import LakatosExamples.SequentialEnvironments

/- One self-contained statement about a supplied sequence of forecasts.
This synthetic trace is for verification, not evidence about real weather. -/
namespace Monitoring.Forecast
open Lakatos LakatosExamples Lakatos.Mechanisms ForecastComparison

/-- Forecast one predicts rain with probability 3/4. The baseline uses 1/4.
In the first 40 rounds the two dry observations occur at indices 6 and 28. -/
def observations (i : ℕ) : Bool := decide (i ≠ 6 ∧ i ≠ 28)

def pair : Fraction × Fraction :=
  (⟨3/4, by norm_num⟩, ⟨1/4, by norm_num⟩)

def record (n : ℕ) : Fin n → (Fraction × Fraction) × Bool :=
  fun i => (pair, observations i.val)

def report (n : ℕ) : Report :=
  ((forecast "").rule n).val ((), record n)

/- An exact result proof tied to the executable rule, with no floating point. -/
set_option maxRecDepth 8192 in
theorem result : report 40 = (9/20, 29/300, 259/300) := by
  decide +kernel

/-- At this index the reported lower bound is positive. -/
theorem positive : 0 < (report 40).2.1 := by rw [result]; norm_num

end Monitoring.Forecast
