import Lakatos.Mechanisms.ForecastComparison

namespace LakatosTest.Confidence
open Lakatos Sequential Mechanisms.ForecastComparison MeasureTheory
open scoped ENNReal

/-- Both sides of the time grid boundary use exact rational values. -/
theorem transition :
    epoch 63 = 0 ∧ epoch 64 = 1 ∧ epoch 255 = 1 ∧ epoch 256 = 2 ∧
    summarize 5 (n := 0) Fin.elim0 = (0, 0, 0) ∧
    summarize 5 (fun _ : Fin 64 => (0:ℚ)) = (0, -3/8, 3/8) := by
  decide +kernel

/-- Swap the forecasts and the observed and conditional targets must change sign.
Here we check the exact output for a non-constant path. -/
theorem swap_example :
    let a := summarize 5 ![(1:ℚ)/2, -1, 0]
    let b := summarize 5 ![-(1:ℚ)/2, 1, 0]
    a.1 = -b.1 ∧ a.2.1 = -b.2.2 ∧ a.2.2 = -b.2.1 := by decide +kernel

/-- A single win can refute the claim of never having an advantage
even though the arithmetic average is negative. -/
theorem distinct_questions :
    let d : Fin 3 → ℚ := ![1/4, -1/2, -1/2]
    (∃ i, 0 < d i) ∧ (∑ i, d i) / 3 < 0 := by decide +kernel

/-- A simultaneous band remains valid on a data-dependent inspection date. -/
theorem inspected {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : Filtration ℕ m) (x : ℕ → Ω → ℝ)
    (hx : ∀ i, Measurable[F (i+1)] (x i)) (bound : ∀ i w, |x i w| ≤ 1)
    (index : ℕ → Ω → ℕ) (inspect : Ω → ℕ) :
    P {w | let n := inspect w
           let j := index n w
           let r := Bounded.band (Bounded.rate j : ℝ) (5 + (j:ℝ))
             (fun i : Fin n => x i.val w)
           Bounded.target P F x n w ∉ Set.Icc r.1 r.2} ≤ 3/100 := by
  simpa using ((Bounded.grid (P := P) F x 5 index hx bound).at_time inspect).trans
    Bounded.risk_five

end LakatosTest.Confidence
