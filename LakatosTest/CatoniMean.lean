import Lakatos.Mechanisms.CatoniMean
import LakatosTest.Fresh

/- Is the mean above 0 and below 6? The answers on a fixed record, the bound for
independent draws from an unbounded law, and a tuning chosen too late. -/
namespace LakatosTest.CatoniMean
open Lakatos Mechanisms.CatoniMean Sequential Sequential.Catoni MeasureTheory ProbabilityTheory
open scoped ENNReal

def ask : Question := (⟨1, by norm_num⟩, 0, 6)

/-- Observe 3, 2, 4 and 3, with variance at most 1 and error budget 1/10. -/
def recorded : Fin 5 → Bool × Bool :=
  (rule (1/10) 1).along ((), ![(ask, 3), (ask, 2), (ask, 4), (ask, 3)])

theorem replies : recorded =
    ![(false, false), (false, false), (false, true), (true, true), (true, true)] := by
  decide +kernel

-- The same check by running the rule instead of proving the equation.
#guard recorded = ![(false, false), (false, false), (false, true), (true, true), (true, true)]

/-- The confidence set itself can be tested at any candidate. -/
theorem members : let h : Fin 4 → ℚ × ℚ := ![(1, 3), (1, 2), (1, 4), (1, 3)]
    (3 : ℚ) ∈ region (1/10) 1 h ∧ (0 : ℚ) ∉ region (1/10) 1 h ∧ (6 : ℚ) ∉ region (1/10) 1 h := by
  decide +kernel

/-- **Independent draws.** The law may have unbounded values. Its mean is unknown
and its variance is at most `v`. -/
theorem independent (ν : Measure ℚ) [IsProbabilityMeasure ν] (v : ℚ)
    (sq : MemLp (fun y : ℚ => (y : ℝ)) 2 ν)
    (var : ∫ y, ((y : ℝ) - ∫ z, (z : ℝ) ∂ν)^2 ∂ν ≤ v) (A : Analyst Question (Bool × Bool)) :
    let G := game (1/20) v (fun n (w : ℕ → ℚ) => w n) measurable_pi_apply
    Measure.infinitePi (fun _ : ℕ => ν) {w | ∃ n,
      ((G.signal A (n+1) w).1 = true ∧ ∫ z, (z : ℝ) ∂ν ≤ (G.action A n w).2.1) ∨
      ((G.signal A (n+1) w).2 = true ∧ ((G.action A n w).2.2 : ℝ) ≤ ∫ z, (z : ℝ) ∂ν)} ≤ 1/20 := by
  intro G
  refine (wrong_le (α := 1/20) Fresh.past Fresh.draw_measurable (fun n => .of_condExp
    (Fresh.past.le n) (sq.comp_measurePreserving (measurePreserving_eval_infinitePi _ n))
    (Fresh.condExp_draw ν (measurable_of_countable _) n) ?_) A).trans_eq ?_
  · filter_upwards [Fresh.condExp_draw ν
      (f := fun y : ℚ => ((y : ℝ) - ∫ z, (z : ℝ) ∂ν)^2) (measurable_of_countable _) n] with w hw
    exact hw.trans_le var
  · rw [show (((1/20 : ℚ)) : ℝ) = 1/20 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp

/-- **The tuning must come before the observation.** The values 1 and -1 are
equally likely, so the mean is 0 and the variance is 1. Taking the sign of the
tuning from the observation gives a factor with mean 5/3. A tuning fixed in
advance keeps the mean at most 1. -/
theorem late_tuning : (factor (1 : ℚ) 1 1 + factor 1 (-1) (-1)) / 2 = 5/3 ∧
    ∀ l : ℚ, (factor 1 l 1 + factor 1 l (-1)) / 2 ≤ 1 := by
  refine ⟨by decide +kernel, fun l => ?_⟩
  have z : 0 < 1 + l^2 * 1 / 2 := by positivity
  rw [factor, factor, ← add_div, div_div, div_le_one (by positivity)]
  linarith [influence_le (l * 1), influence_le (l * -1)]

/-- Nonnegative tunings can be chosen too late as well. Counting only the
observations that came out high gives a factor with mean 4/3. -/
theorem late_nonneg : (factor (1 : ℚ) 1 1 + factor 1 0 (-1)) / 2 = 4/3 := by decide +kernel

end LakatosTest.CatoniMean
