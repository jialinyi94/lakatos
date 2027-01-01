import Lakatos.Inputs
import Lakatos.Sequential.Wealth
import Mathlib.Probability.Notation

/- Test whether a yes or no observation is yes with chance above `c`. The
analyst sees the exact evidence after every observation, and stakes a share of
it on the next one. -/
namespace Lakatos.Mechanisms.BernoulliTesting
open MeasureTheory ProbabilityTheory Sequential
open scoped ENNReal

/-- A yes counts as one and a no as zero. -/
def bit (x : Bool) : Fraction := if x then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

/-- The action is the share staked and the private input is the observation.
Signal `n` is the evidence after `n` observations, and signal zero is one. A yes
multiplies the stake by `1 / c` and a no loses it. The guarantees need `0 < c`.
For `c = 0` evidence never grows. -/
def rule (c : ℚ) : ResearchGame Unit (Fraction × Bool) ℚ :=
  fun _ => ⟨fun a => wealth c fun i => ((a.2 i).1, bit (a.2 i).2), measurable_of_countable _⟩

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The rule played with the observations `x 0, x 1, ...`. -/
def game (c : ℚ) (x : ℕ → Ω → Bool) (hx : ∀ n, Measurable (x n)) : ResearchGame Ω Fraction ℚ :=
  (rule c).withInputs (fun _ => ()) measurable_const x hx

variable {P : Measure Ω} [IsProbabilityMeasure P] {c : ℚ} {x : ℕ → Ω → Bool}
  (F : Filtration ℕ m) (hc : 0 < c) (hx : ∀ n, Measurable[F (n+1)] (x n))
  (null : ∀ n, P⟦{w | x n w = true} | F n⟧ ≤ᵐ[P] fun _ => (c : ℝ))
  (A : Analyst Fraction ℚ)

theorem signal_eq (hx : ∀ n, Measurable (x n)) (n : ℕ) (w : Ω) :
    (game c x hx).signal A n w =
      wealth c fun i : Fin n => ((game c x hx).action A i.val w, bit (x i.val w)) :=
  (ResearchGame.equations _ A w n).1

/-- The analyst stakes before the observation is available. -/
theorem stake_measurable (hx : ∀ n, Measurable[F (n+1)] (x n)) (n : ℕ) :
    Measurable[F n] ((game c x fun n => (hx n).mono (F.le _) le_rfl).action A n) :=
  (A n).property.comp (ResearchGame.view_adapted _ A F
    (ResearchGame.available_withInputs F _ _ _ measurable_const hx) n)

private theorem bit_measurable (hx : ∀ n, Measurable[F (n+1)] (x n)) (n : ℕ) :
    Measurable[F (n+1)] fun w => bit (x n w) := (measurable_of_finite bit).comp (hx n)

omit [IsProbabilityMeasure P] in
private theorem bit_null (null : ∀ n, P⟦{w | x n w = true} | F n⟧ ≤ᵐ[P] fun _ => (c : ℝ)) (n : ℕ) :
    P[fun w => ((bit (x n w)).val : ℝ) | F n] ≤ᵐ[P] fun _ => (c : ℝ) := by
  have e : (fun w => ((bit (x n w)).val : ℝ)) = {w | x n w = true}.indicator fun _ => 1 := by
    ext w; by_cases h : x n w = true <;> simp [bit, h]
  rw [e]; exact null n

include hc null

/-- **Look after every observation.** If each observation is a yes with chance at
most `c` given the past, the chance that the evidence ever reaches `1 / α` is at
most `α`. -/
theorem crosses_le (α : ℚ) :
    P {w | ∃ n, 1 ≤ α * (game c x fun n => (hx n).mono (F.le _) le_rfl).signal A n w} ≤
      ENNReal.ofReal α := by
  simp only [signal_eq]
  exact wealth_crosses_le hc (stake_measurable F A hx) (bit_measurable F hx) (bit_null F null) α

/-- The evidence has mean at most one after any fixed number of observations. -/
theorem mean_le (n : ℕ) :
    ∫⁻ w, ENNReal.ofReal ((game c x fun n => (hx n).mono (F.le _) le_rfl).signal A n w) ∂P ≤ 1 := by
  simp only [signal_eq]
  exact wealth_mean_le hc (stake_measurable F A hx) (bit_measurable F hx) (bit_null F null) n

end Lakatos.Mechanisms.BernoulliTesting
