import Lakatos.Project
import LakatosExamples.SequentialEnvironments

/- One project, two monitoring questions, a single 5% bound. The two
experiments share a clock and a filtration. They can inform one another.
There is no independence assumption between the report streams. -/
namespace Monitoring
open Lakatos Sequential Mechanisms LakatosExamples MeasureTheory
open scoped ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) (F : Filtration ℕ m)
    (outcome : ℕ → Ω → Bool) (predictions : ℕ → Ω → Fraction × Fraction)
    (sensor : ℕ → Ω → ℚ) (question : ℕ → Ω → CatoniMean.Question) (μ : ℝ)

/-- The interval misses the running average of expected Brier improvements. -/
def forecastError : Set Ω :=
  {w | ∃ n, Bounded.target P F (ForecastComparison.gains brier outcome predictions) n w ∉
    ForecastComparison.interval (((forecast "").rule n).val
      ((), fun i => (predictions i.val w, outcome i.val w)))}

/-- Either of the two released comparisons makes a false assertion. -/
def sensorError : Set Ω :=
  {w | ∃ n : ℕ,
    let signal := ((catoni "").rule (n+1)).val
      ((), fun i => (question i.val w, sensor i.val w))
    (signal.1 = true ∧ μ ≤ (question n w).2.1) ∨
    (signal.2 = true ∧ ((question n w).2.2 : ℝ) ≤ μ)}

variable [IsProbabilityMeasure P]

theorem forecast_valid (ho : ∀ i, Measurable[F (i+1)] (outcome i))
    (hq : ∀ i, Measurable[F i] (predictions i)) :
    P (forecastError P F outcome predictions) ≤ 3/100 :=
  (show P (forecastError P F outcome predictions) ≤ Bounded.risk 5 from
    ForecastComparison.stream 5 brier (measurable_of_countable _) outcome P F ho
      predictions hq).trans Bounded.risk_five

/-- Only the tuning must be known before the reading. The simultaneous
comparison theorem even permits choosing cutoffs after seeing the reading. -/
theorem sensor_valid (hx : ∀ i, Measurable[F (i+1)] (sensor i))
    (hm : ∀ i, Moments P (F i) (fun w => (sensor i w : ℝ)) μ 1)
    (hl : ∀ i, Measurable[F i] (fun w => (question i w).1.val)) :
    P (sensorError sensor question μ) ≤ 1/50 := by
  have cov := Catoni.never_wrong (v := 1) (μ := μ) hx (by simpa using hm)
    (l := fun i w => (question i w).1.val) hl (fun i w => (question i w).1.2) (1/50)
  refine (measure_mono ?_).trans (cov.trans ?_)
  · rintro w ⟨n, yes | yes⟩
    · refine ⟨n+1, (question n w).2.1, Or.inl ⟨?_, yes.2⟩⟩
      exact of_decide_eq_true yes.1
    · refine ⟨n+1, (question n w).2.2, Or.inr ⟨?_, yes.2⟩⟩
      exact of_decide_eq_true yes.1
  · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num

/-- The project covers every time, both types of statement and both directions. -/
theorem project_valid (ho : ∀ i, Measurable[F (i+1)] (outcome i))
    (hq : ∀ i, Measurable[F i] (predictions i))
    (hx : ∀ i, Measurable[F (i+1)] (sensor i))
    (hm : ∀ i, Moments P (F i) (fun w => (sensor i w : ℝ)) μ 1)
    (hl : ∀ i, Measurable[F i] (fun w => (question i w).1.val)) :
    P (forecastError P F outcome predictions ∪ sensorError sensor question μ) ≤ 1/20 := by
  refine Project.combine Set.Subset.rfl (forecast_valid P F outcome predictions ho hq)
    (sensor_valid P F sensor question μ hx hm hl) ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end Monitoring
