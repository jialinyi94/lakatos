import Lakatos.Mechanisms.RandomizedResponse
import Lakatos.Privacy.Generalization
import LakatosTest.RandomizedResponse

/- A private mechanism, and a mechanism that shows the table. -/
namespace LakatosTest.Privacy
open Lakatos Mechanisms RandomizedResponse MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Report the bit in row `i` by randomized response with `p = 3/4`. -/
noncomputable def report {n : ℕ} (i : Fin n) : Kernel (Fin n → Bool) Bool :=
  ⟨fun s => (coin (3/4) (1/4)).map (respond (s i)), measurable_of_finite _⟩

/-- This report is private with parameter `log 3`, since 3/4 is three times 1/4. -/
theorem report_private {n : ℕ} (i : Fin n) : Private (report i) (Real.log 3) 0 := by
  have three : ENNReal.ofReal (Real.exp (Real.log 3)) = 3 := by
    rw [Real.exp_log (by norm_num)]; norm_num
  have law (b : Bool) (E : Set Bool) : (coin (3/4) (1/4)).map (respond b) E =
      3/4 * Measure.dirac b E + 1/4 * Measure.dirac (!b) E := by
    rw [coin, Measure.map_add _ _ (measurable_of_finite _), Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' (measurable_of_finite _), Measure.map_dirac' (measurable_of_finite _)]
    simp [respond]
  have up : (3/4 : ℝ≥0∞) ≤ 3 * (1/4) := by rw [mul_one_div]
  have low : (1/4 : ℝ≥0∞) ≤ 3 * (3/4) := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num
  have self (c : ℝ≥0∞) : c ≤ 3 * c := le_mul_of_one_le_left' (by norm_num)
  have any (b b' : Bool) (E : Set Bool) : (coin (3/4) (1/4)).map (respond b) E ≤
      3 * (coin (3/4) (1/4)).map (respond b') E := by
    rw [law, law]
    rcases Bool.eq_or_eq_not b b' with rfl | rfl
    · exact self _
    · rw [Bool.not_not, mul_add, ← mul_assoc, ← mul_assoc, add_comm (3 * (3/4) * _)]
      gcongr
  intro s j a E _
  rw [three, add_zero]
  exact any _ _ E

section Table
variable {n : ℕ}

/-- Showing the table is not private, unless `δ` is at least 1. -/
theorem table_not_private (i : Fin n) (ε : ℝ) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ Private (Kernel.id : Kernel (Fin n → ℝ) (Fin n → ℝ)) ε δ := by
  intro h
  have := h 0 i 1 {0} (measurableSet_singleton 0)
  have ne : Function.update (0 : Fin n → ℝ) i 1 ∉ ({0} : Set (Fin n → ℝ)) := fun e => by
    simpa using congrFun (Set.mem_singleton_iff.mp e) i
  rw [Kernel.id_apply, Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem ne] at this
  simp only [mul_zero, zero_add] at this
  exact absurd hδ (not_lt.mpr this)

/-- **Without privacy the statement fails.** Someone who sees the table can ask
for the share of rows that are in the table. It is 1 among the rows and 0 in a
population without atoms, for every table and every size. -/
theorem table_overfits (hn : 0 < n) (μ : Measure ℝ) [NullSingletonClass μ] (s : Fin n → ℝ) :
    let q (p : (Fin n → ℝ) × ℝ) : ℝ := if ∃ i, p.1 i = p.2 then 1 else 0
    Measurable q ∧ |(∑ i, q (s, s i)) / n - ∫ x, q (s, x) ∂μ| = 1 := by
  intro q
  constructor
  · refine Measurable.ite ?_ measurable_const measurable_const
    rw [show {p : (Fin n → ℝ) × ℝ | ∃ i, p.1 i = p.2} = ⋃ i, {p | p.1 i = p.2} by ext; simp]
    exact .iUnion fun i =>
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  · have zero : ∫ x, q (s, x) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      have : μ (Set.range s) = 0 := (Set.finite_range s).measure_zero μ
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with x hx
      simp only [q, Pi.zero_apply, ite_eq_right_iff]
      exact fun h => absurd h hx
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [zero, q, div_self n0]

end Table
end LakatosTest.Privacy
