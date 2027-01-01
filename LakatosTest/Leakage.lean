import Lakatos.Leakage
import LakatosTest.Feedback

/- Leakage of one bit, and a comparison of the bound with the exact risk. -/
namespace LakatosTest.Leakage
open Lakatos.Leakage Lakatos.Selection MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Binary feedback.** A yes or no answer has leakage factor at most 2, which
is one bit. -/
theorem binary {Ω : Type*} (D : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (y : Ω → Bool) : leakage P D y ≤ 2 := by
  simpa using leakage_le_card (P := P) (D := D) (y := y) Finset.univ (by simp)

section Exact
open Feedback
variable {P : Measure World} [IsProbabilityMeasure P] (fair : ∀ w, P {w} = 1/32)
include fair

/-- On the two signals of `Feedback` the bound is 2/32 for both. It is exact for
the parity. For the half the risk is 1/32. One bit alone does not ensure 5%. -/
theorem bound_and_risk :
    (∀ y, selectionRisk P (shown y) err ≤ 2 * (1/32)) ∧
    selectionRisk P (shown even) err = 2 * (1/32) ∧
    selectionRisk P (shown half) err < 2 * (1/32) := by
  have fixed (h : Bool) : P (err h) ≤ 1/32 := by cases h <;> simp [err, fair]
  have two : (2 : ℝ≥0∞) * (1/32) = 2/32 := by rw [mul_one_div]
  refine ⟨fun y => ?_, by rw [risk_even fair, two], ?_⟩
  · refine (selectionRisk_le_card (measurable_of_finite y) Finset.univ (by simp) err_measurable
      fixed).trans (min_le_right _ _ |>.trans ?_)
    simp
  · rw [risk_half fair, two, ← ENNReal.toReal_lt_toReal] <;> norm_num [ENNReal.div_eq_top]

/-- **Processing must not look at the data again.** A constant signal leaks
nothing. Combined with the parity as supposed noise, it leaks a full bit. In
`leakage_process` the noise must be independent of the data. -/
theorem reread : leakage P ⊤ (fun _ : World => ()) = 1 ∧
    leakage P ⊤ (fun w => (fun (_ : Unit) (u : Bool) => u) () (even w)) = 2 := by
  have some (w : World) (s : Set World) (h : w ∈ s) : P s ≠ 0 := fun h0 => by
    have := measure_mono_null (Set.singleton_subset_iff.mpr h) h0
    simp [fair] at this
  constructor
  · rw [leakage_visible (D := ⊤) (y := fun _ : World => ()) fun _ => MeasurableSpace.measurableSet_top]
    simp
  · change leakage P ⊤ even = 2
    rw [leakage_visible (D := ⊤) (y := even) fun _ => MeasurableSpace.measurableSet_top, tsum_fintype,
      Fintype.sum_bool, if_neg (some 0 _ (by simp [even])), if_neg (some 1 _ (by simp [even]))]
    norm_num

end Exact

end LakatosTest.Leakage
