import Lakatos.Mechanisms.Thresholdout.Privacy

/- Thresholdout: single queries, numbers for the privacy bound, and why an answer
needs noise. -/
namespace LakatosTest.Thresholdout
open Lakatos Mechanisms Thresholdout MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A close guess is returned and uses no budget. -/
theorem close_guess : step (3/4) (1, 0) (1/2) (1/4) (0, 0, 0) = ((1, 0), .inr (1/4)) := by
  have : ¬ (3/4 : ℝ) + 0 + 0 < |1/2 - 1/4| := by rw [abs_of_nonneg] <;> norm_num
  simp only [step, one_ne_zero, if_false, this]

/-- A guess far from the mean on the table uses budget, and the noisy mean is returned. -/
theorem far_guess : step (3/4) (1, 0) 1 0 (0, 1/8, 5) = ((0, 5), .inr (9/8)) := by
  have : (3/4 : ℝ) + 0 + 0 < |1 - 0| := by rw [abs_of_nonneg] <;> norm_num
  simp only [step, one_ne_zero, if_false, this, if_true]
  norm_num

/-- Without budget every query is refused. -/
theorem refused (T g v b : ℝ) (w : Noise) : step T (0, g) v b w = ((0, g), .inl ()) := by
  simp [step]

/-- With 2000 rows, noise 1/10 and budget 10 the whole record is private with
parameter 1/10, for every analyst and every number of queries. -/
theorem numbers {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] {φ : Q × X → ℝ}
    {guess : Q → ℝ} (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer)
    (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (t : ℕ) :
    Private (record (n := 2000) (3/4) 10 hφ hg A (1/10) t) (1/10) 0 := by
  have := record_private (n := 2000) (3/4) 10 hφ hg A (σ := 1/10) (by norm_num) φ_nn φ_le t
  norm_num at this ⊢
  exact this

/-- The mean without noise is not private, for any parameter and any size. -/
theorem exact_mean_not_private {n : ℕ} (i : Fin n) (ε : ℝ) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ Private (Kernel.deterministic (fun s : Fin n → ℝ => mean (Q := Unit) Prod.snd s ())
      (by unfold mean; fun_prop)) ε δ := by
  intro h
  have h := h 0 i 1 {0} (measurableSet_singleton 0)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (i.pos).ne'
  have zero : mean (Q := Unit) Prod.snd (0 : Fin n → ℝ) () = 0 := by simp [mean]
  have one : mean (Q := Unit) Prod.snd (Function.update (0 : Fin n → ℝ) i 1) () = 1 / n := by
    simp [mean, Function.update_apply]
  rw [Kernel.deterministic_apply, Kernel.deterministic_apply, zero, one,
    Measure.dirac_apply_of_mem (Set.mem_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (by simpa using hn), mul_zero, zero_add] at h
  exact absurd hδ (not_lt.mpr h)

end LakatosTest.Thresholdout
