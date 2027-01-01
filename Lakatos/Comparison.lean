import Mathlib.MeasureTheory.Integral.Layercake

/- A comparison of two measures on events, extended to functions. -/
namespace Lakatos
open MeasureTheory
open scoped ENNReal

/-- If `μ E ≤ C * ν E + d` for every event, the same holds for the integrals of
every function with values in [0,1]. -/
theorem lintegral_le_of_events {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {C d : ℝ≥0∞}
    (h : ∀ E, MeasurableSet E → μ E ≤ C * ν E + d) {f : α → ℝ≥0∞} (hf : Measurable f)
    (le_one : ∀ a, f a ≤ 1) : ∫⁻ a, f a ∂μ ≤ C * ∫⁻ a, f a ∂ν + d := by
  have cake (ρ : Measure α) : ∫⁻ a, f a ∂ρ = ∫⁻ t in Set.Ioi (0:ℝ), ρ {a | t < (f a).toReal} := by
    rw [← lintegral_eq_lintegral_meas_lt ρ (.of_forall fun _ => ENNReal.toReal_nonneg)
      hf.ennreal_toReal.aemeasurable]
    exact lintegral_congr fun a =>
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (le_one a))).symm
  have anti (ρ : Measure α) : Measurable fun t : ℝ => ρ {a | t < (f a).toReal} :=
    Antitone.measurable fun s t hst => measure_mono fun a ha => hst.trans_lt ha
  have small (t : ℝ) : μ {a | t < (f a).toReal} ≤
      C * ν {a | t < (f a).toReal} + (Set.Iio (1:ℝ)).indicator (fun _ => d) t := by
    by_cases ht : t < 1
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr ht)]
      exact h _ (measurableSet_lt measurable_const hf.ennreal_toReal)
    · rw [show {a | t < (f a).toReal} = ∅ from Set.eq_empty_of_forall_notMem fun a ha =>
        ht (lt_of_lt_of_le ha (ENNReal.toReal_mono ENNReal.one_ne_top (le_one a)))]
      simp
  calc ∫⁻ a, f a ∂μ ≤ ∫⁻ t in Set.Ioi (0:ℝ), (C * ν {a | t < (f a).toReal} +
          (Set.Iio (1:ℝ)).indicator (fun _ => d) t) := by
        rw [cake]; exact lintegral_mono small
    _ = _ := by
        rw [lintegral_add_left ((anti _).const_mul C), lintegral_const_mul C (anti _), ← cake,
          lintegral_indicator measurableSet_Iio, lintegral_const,
          Measure.restrict_restrict measurableSet_Iio, Measure.restrict_apply_univ,
          Set.inter_comm, Set.Ioi_inter_Iio]
        simp

end Lakatos
