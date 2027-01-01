import Lakatos.Mechanisms.Thresholdout.Accuracy
import Lakatos.Mechanisms.Thresholdout.ApproximatePrivacy
import Lakatos.Mechanisms.Thresholdout.Discrete
import Mathlib.Analysis.Complex.ExponentialBounds

/- Thresholdout: single queries, numbers for the privacy bound and the accuracy, and
why an answer needs noise. -/
namespace LakatosTest.Thresholdout
open Lakatos Mechanisms Thresholdout MeasureTheory ProbabilityTheory ResearchGame
open scoped ENNReal

/-- A close guess is returned and uses no budget. -/
theorem close_guess : step (3/4 : ℝ) (1, 0) (1/2) (1/4) (0, 0, 0) = ((1, 0), .inr (1/4)) := by
  have : ¬ (3/4 : ℝ) + 0 + 0 < |1/2 - 1/4| := by rw [abs_of_nonneg] <;> norm_num
  simp only [step, one_ne_zero, if_false, this]

/-- A guess far from the mean on the table uses budget, and the noisy mean is returned. -/
theorem far_guess : step (3/4 : ℝ) (1, 0) 1 0 (0, 1/8, 5) = ((0, 5), .inr (9/8)) := by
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
    Private (record (n := 2000) (3/4) 10 hφ hg A laplace (1/10) t) (1/10) 0 := by
  have := record_private (n := 2000) (3/4) 10 hφ hg A (σ := 1/10) (by norm_num) φ_nn φ_le t
  norm_num at this ⊢
  exact this

/-- For a large budget the second privacy bound can be much better. With 20000 rows, noise
1/10 and budget 10000, the first bound has parameter 10. The second has parameter 1/2
and an error term of at most `exp (-11)`. -/
theorem large_budget {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] {φ : Q × X → ℝ}
    {guess : Q → ℝ} (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer)
    (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (t : ℕ) :
    Private (record (n := 20000) (3/4) 10000 hφ hg A laplace (1/10) t) 10 0 ∧
      Private (record (n := 20000) (3/4) 10000 hφ hg A laplace (1/10) t) (1/2)
        (ENNReal.ofReal (Real.exp (-11))) := by
  constructor
  · have := record_private (n := 20000) (3/4) 10000 hφ hg A (σ := 1/10) (by norm_num) φ_nn φ_le t
    norm_num at this
    exact this
  · refine (record_private_approx (n := 20000) (3/4) 10000 hφ hg A (σ := 1/10) (by norm_num)
      φ_nn φ_le t 5 (1/2)).mono le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    norm_num

/-- The chance 255/256 to continue: one byte stops the count with one of its 256 values. -/
noncomputable def byte : unitInterval := ⟨255/256, by norm_num, by norm_num⟩

private theorem byte_log : 1/256 ≤ Real.log (1 / byte) ∧ Real.log (1 / byte) ≤ 1/255 := by
  rw [show (1 : ℝ) / byte = 256/255 by norm_num [byte]]
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 256/255 by norm_num)
  have h' := Real.log_le_sub_one_of_pos (show (0:ℝ) < 256/255 by norm_num)
  norm_num at h h' ⊢
  exact ⟨h, h'⟩

/-- Noise from bytes, budget 1, and queries with values 0 and 1: the record is private with
parameter 8/255, for a table of any size. -/
theorem byte_private {n : ℕ} (hn : 0 < n) {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    {φ : Q × X → ℝ} {guess : Q → ℝ} (hφ : Measurable φ) (hg : Measurable guess)
    (A : Analyst Q Answer) (binary : ∀ p, φ p = 0 ∨ φ p = 1) (t : ℕ) :
    Private (record (n := n) (3/8) 1 hφ hg A (gridNoise (1 / n)) (gridScale (1 / n) byte) t)
      (8/255) 0 :=
  (record_private_grid hφ hg A (3/8) 1 hn (by norm_num [byte]) (by norm_num [byte]) binary t).mono
    (by push_cast; linarith [byte_log.2]) le_rfl

/-- The same noise with 73728 rows: ten queries are answered within 1/2, except with chance
1/10, until a guess has missed by more than 1/4. -/
theorem byte_accurate {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] {φ : Q × X → ℝ}
    {guess : Q → ℝ} (μ : Measure X) [IsProbabilityMeasure μ] (hφ : Measurable φ)
    (hg : Measurable guess) (A : Analyst Q Answer) (binary : ∀ p, φ p = 0 ∨ φ p = 1) :
    (law (gridNoise (1 / (73728 : ℕ))) μ 73728 (gridScale (1 / (73728 : ℕ)) byte)).real
      {w | ∃ i < 10, misses μ hφ hg A (1/2) 1 (i+1) w < 1 ∧
        ¬ ∃ r, signal (game (3*(1/2)/4) 1 hφ hg) A (i+1) w = .inr r ∧
          |r - population φ μ (action (game (3*(1/2)/4) 1 hφ hg) A i w)| < 1/2} ≤ 1/10 := by
  have log : Real.log 400 ≤ 6 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (6 : ℝ) = (6 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6)
  refine accurate_grid hφ hg A μ (by norm_num) (by norm_num [byte]) (by norm_num [byte])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos binary ?_ ?_
  · rw [show (4 * ((10 : ℕ) : ℝ) / (1/10)) = 400 by norm_num]
    push_cast
    linarith [byte_log.1]
  · push_cast
    linarith [byte_log.2]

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

section Accuracy
variable {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] {φ : Q × X → ℝ} {guess : Q → ℝ}
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- If every guess is within `τ/2` of the population mean, then all `m` queries are
answered within `τ`, except with chance `β`. Budget 1 is enough. -/
theorem good_guesses {n m : ℕ} {τ β : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hm : 0 < m) (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer)
    (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (size : 2 / (scale τ β m * (τ / 8)) ≤ n)
    (good : ∀ q, |population φ μ q - guess q| ≤ τ / 2) :
    (law laplace μ n (scale τ β m)).real {w | ∃ i < m, ¬ ∃ r,
      signal (game (3*τ/4) 1 hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) 1 hφ hg) A i w)| < τ} ≤ β := by
  have := accurate (B := 1) μ hτ hτ' hβ hβ' hm one_pos hφ hg A φ_nn φ_le (by simpa using size)
  simpa [misses, fun q => not_lt.mpr (good q)] using this

/-- With about 1.4 million rows and budget 1, a hundred queries are answered within
0.1, with chance 95%, as long as no guess has missed by more than 0.05. -/
theorem hundred_queries (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer)
    (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) :
    (law laplace μ 1382400 (scale (1/10) (1/20) 100)).real {w | ∃ i < 100,
      misses μ hφ hg A (1/10) 1 (i+1) w < 1 ∧ ¬ ∃ r,
        signal (game (3*(1/10)/4) 1 hφ hg) A (i+1) w = .inr r ∧
          |r - population φ μ (action (game (3*(1/10)/4) 1 hφ hg) A i w)| < 1/10} ≤ 1/20 := by
  refine accurate μ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos hφ hg A φ_nn φ_le ?_
  have h : Real.log 8000 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (9 : ℝ) = (9 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact le_trans (by norm_num : (8000 : ℝ) ≤ 2.718 ^ 9)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9)
  have h0 : 0 < Real.log 8000 := Real.log_pos (by norm_num)
  have e : 2 * ((1 : ℕ) : ℝ) / (scale (1/10) (1/20) 100 * ((1/10) / 8)) =
      153600 * Real.log 8000 := by
    unfold scale
    norm_num
    field_simp
    norm_num
  rw [e]
  push_cast
  linarith

/-- For a budget of a million, the second condition on the number of rows asks for
less than the first. Here there are a million queries, `τ = 0.1` and `β = 0.05`. -/
theorem square_root_wins : 80 * √(((10^6 : ℕ) : ℝ) *
      Real.log (1 / ((1/10) / 8 * ((1/20) / (2 * (10^6 : ℕ)))))) /
      ((1/10) / 8 * scale (1/10) (1/20) (10^6)) <
    2 * ((10^6 : ℕ) : ℝ) / (scale (1/10) (1/20) (10^6) * ((1/10) / 8)) := by
  have hσ : 0 < scale (1/10) (1/20) (10^6) := by
    have : 0 < Real.log (4 * ((10^6 : ℕ) : ℝ) / (1/20)) := Real.log_pos (by norm_num)
    unfold scale; positivity
  rw [mul_comm (scale _ _ _)]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have h : Real.log (1 / ((1/10) / 8 * ((1/20) / (2 * ((10^6 : ℕ) : ℝ))))) ≤ 22 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (22 : ℝ) = (22 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact le_trans (by norm_num : _ ≤ (2.718 : ℝ) ^ 22)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 22)
  have root : √(((10^6 : ℕ) : ℝ) *
      Real.log (1 / ((1/10) / 8 * ((1/20) / (2 * (10^6 : ℕ)))))) ≤ 5000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by push_cast at h ⊢; linarith⟩
  push_cast at root ⊢
  linarith

end Accuracy
end LakatosTest.Thresholdout
