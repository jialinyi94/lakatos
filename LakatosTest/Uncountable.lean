import Lakatos.Sequential.Evidence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- Why `Safe.choose` needs countably many choices. The world is a real number
with a continuous distribution, and it is already known. Choice h bets that the
number is exactly h, and wins without bound if so. -/
namespace LakatosTest.Uncountable
open MeasureTheory Lakatos.Sequential
open scoped ENNReal

noncomputable def gain (h x : ℝ) : ℝ≥0∞ := if x = h then ⊤ else 0

variable (P : Measure ℝ)

/-- Every fixed choice is safe, because it almost surely loses. -/
theorem fixed_safe [NullSingletonClass P] (h : ℝ) : Safe P inferInstance (gain h) := by
  intro B _
  have : gain h =ᵐ[P.restrict B] 0 := by
    have : ∀ᵐ x ∂(P.restrict B), x ≠ h := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [this] with x hx
    simp [gain, hx]
  rw [lintegral_congr_ae this]
  simp

/-- Choosing the number that is already known is not. -/
theorem chosen_unsafe [IsProbabilityMeasure P] : ¬ Safe P inferInstance fun x => gain x x := by
  intro h
  simpa [gain] using h Set.univ .univ

/-- That choice reaches any threshold with certainty. -/
theorem chosen_crosses [IsProbabilityMeasure P] (b : ℝ≥0∞) : P {x | b ≤ gain x x} = 1 := by
  simp [gain]

/-- Such distributions exist, for example the uniform one on [0, 1]. -/
example : ∃ P : Measure ℝ, NullSingletonClass P ∧ IsProbabilityMeasure P :=
  ⟨volume.restrict (Set.Icc (0 : ℝ) 1), inferInstance, ⟨by simp⟩⟩

end LakatosTest.Uncountable
