import Lakatos.Mechanisms.PairedComparison
import LakatosTest.Fresh

/- Two probability forecasts of the same yes or no event, compared by squared
error. The evidence on a fixed record, a baseline that no forecast improves on,
and a repeated event for which the bound fails. -/
namespace LakatosTest.PairedComparison
open Lakatos Mechanisms.PairedComparison MeasureTheory ProbabilityTheory
open scoped ENNReal

def zero : Fraction := ⟨0, by norm_num⟩
def half : Fraction := ⟨1/2, by norm_num⟩
def most : Fraction := ⟨3/4, by norm_num⟩
def one : Fraction := ⟨1, by norm_num⟩

/-- Squared error of a probability forecast. -/
def brier (p : Fraction) (o : Bool) : Fraction :=
  ⟨(p.val - if o then 1 else 0) ^ 2, by
    have := p.2; split <;> constructor <;> nlinarith⟩

/-- A forecast of 3/4 against one of 1/2, when the event occurs and when it does
not, then the same forecast twice. -/
def recorded : Fin 4 → ℚ := (rule brier (measurable_of_countable _)).along ((),
  ![(((most, half), one), true), (((most, half), half), false), (((half, half), one), true)])

theorem replies : recorded = ![1, 19/16, 513/512, 513/512] := by decide +kernel

-- The same check by running the rule instead of proving the equation.
#guard recorded = ![1, 19/16, 513/512, 513/512]

abbrev flips (A : Analyst ((Fraction × Fraction) × Fraction) ℚ) (n : ℕ) (w : ℕ → Bool) : ℚ :=
  (game brier (measurable_of_countable _) (fun n (w : ℕ → Bool) => w n)
    measurable_pi_apply).signal A n w

/-- **Candidates chosen during the study.** The event is a fair coin and the
baseline always says one half. The analyst may submit a new candidate in every
round, after seeing all earlier evidence. Evidence 20 is ever reached with chance
at most 1/20. -/
theorem fair_baseline (ν : Measure Bool) [IsProbabilityMeasure ν] (fair : ν.real {true} = 1/2)
    (A : Analyst ((Fraction × Fraction) × Fraction) ℚ)
    (baseline : ∀ n y, ((A n).val y).1.2 = half) :
    Measure.infinitePi (fun _ : ℕ => ν) {w | ∃ n, 1 ≤ 1/20 * flips A n w} ≤ 1/20 := by
  have := crosses_le (loss := brier) (hl := measurable_of_countable _) Fresh.past
    Fresh.draw_measurable A (P := Measure.infinitePi fun _ : ℕ => ν) (fun n => ?_) (1/20)
  · refine this.trans_eq ?_
    rw [show (((1/20 : ℚ)) : ℝ) = 1/20 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  set G := game brier (measurable_of_countable _) (fun n (w : ℕ → Bool) => w n)
    measurable_pi_apply
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let p (w : ℕ → Bool) : ℝ := (G.action A n w).1.1.val
  let s (w : ℕ → Bool) : ℝ := 1/2 - ({true} : Set Bool).indicator (fun _ => 1) (w n)
  have hp : Measurable[Fresh.past n] p :=
    (measurable_of_countable fun a : (Fraction × Fraction) × Fraction => (a.1.1.val : ℝ)).comp
      (action_measurable Fresh.past Fresh.draw_measurable A n)
  have p01 (w : ℕ → Bool) : 0 ≤ p w ∧ p w ≤ 1 :=
    ⟨Rat.cast_nonneg.mpr (G.action A n w).1.1.2.1, by
      change ((G.action A n w).1.1.val : ℝ) ≤ 1; exact_mod_cast (G.action A n w).1.1.2.2⟩
  -- The excess is a square plus a term with conditional mean zero.
  have e : excess brier (fun n (w : ℕ → Bool) => w n) G A n =
      (fun w => (p w - 1/2) ^ 2) + (fun w => 2 * p w - 1) * s := by
    ext w
    have b : (G.action A n w).1.2 = half := baseline n _
    simp only [excess, b, brier, half, Pi.add_apply, Pi.mul_apply, p, s]
    by_cases h : w n = true <;> simp [h] <;> ring
  have hs : Measurable s := (measurable_const.sub
    ((measurable_of_finite (({true} : Set Bool).indicator fun _ => (1:ℝ))).comp
      (measurable_pi_apply n)))
  have mean : μ[s | Fresh.past n] =ᵐ[μ] 0 := by
    have h := Fresh.condExp_draw ν
      (f := fun o => 1/2 - ({true} : Set Bool).indicator (fun _ => (1:ℝ)) o)
      (measurable_of_finite _) n
    refine h.trans (.of_forall fun w => ?_)
    rw [integral_sub (integrable_const _)
      ((integrable_const _).indicator (measurableSet_singleton _)),
      integral_indicator_const _ (measurableSet_singleton _), integral_const, probReal_univ, fair]
    simp
  have bs (w : ℕ → Bool) : |s w| ≤ 1 := by
    simp only [s]; cases w n <;> simp <;> norm_num [abs_le]
  have hq : Measurable[Fresh.past n] fun w => 2 * p w - 1 := (hp.const_mul 2).sub_const 1
  have is : Integrable s μ := .of_bound hs.aestronglyMeasurable 1 (.of_forall bs)
  have iq : Integrable ((fun w => 2 * p w - 1) * s) μ :=
    .of_bound ((hq.mono (Fresh.past.le n) le_rfl).mul hs).aestronglyMeasurable 1
      (.of_forall fun w => by
        rw [Pi.mul_apply, norm_mul]
        refine mul_le_one₀ ?_ (norm_nonneg _) (bs w)
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [p01 w])
  have hsq : Measurable[Fresh.past n] fun w => (p w - 1/2) ^ 2 := (hp.sub_const _).pow_const 2
  have isq : Integrable (fun w => (p w - 1/2) ^ 2) μ :=
    .of_bound (hsq.mono (Fresh.past.le n) le_rfl).aestronglyMeasurable 1 (.of_forall fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [p01 w])
  rw [e]
  filter_upwards [condExp_add isq iq (Fresh.past n),
    condExp_mul_of_stronglyMeasurable_left hq.stronglyMeasurable iq is, mean] with w h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.mul_apply, h3,
    condExp_of_stronglyMeasurable (Fresh.past.le n) hsq.stronglyMeasurable isq]
  simp [sq_nonneg]

/-- Always submit a sure yes against a sure no, and stake everything. -/
def yes_or_no : Analyst ((Fraction × Fraction) × Fraction) ℚ :=
  fun _ => ⟨fun _ => ((one, zero), one), measurable_const⟩

/-- **Equal loss on average, but not given the past.** One fair event is used in
every round, so both forecasts have expected loss one half in each. Evidence 20
is reached with chance at least one half. -/
theorem repeated (P : Measure Bool) (fair : P {true} = 1/2) :
    1/2 ≤ P {w | ∃ n, 1 ≤ 1/20 * (game brier (measurable_of_countable _) (fun _ (w : Bool) => w)
      fun _ => measurable_id).signal yes_or_no n w} := by
  rw [← fair]
  refine measure_mono ?_
  rintro w rfl
  refine ⟨5, ?_⟩
  decide +kernel

end LakatosTest.PairedComparison
