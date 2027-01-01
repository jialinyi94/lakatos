import Mathlib.Probability.Moments.SubGaussian

/- The mean of a query over the rows of a table, and its population mean. For a fixed
query the two are close (Hoeffding's inequality). -/
namespace Lakatos
open MeasureTheory ProbabilityTheory

variable {n : ℕ} {X Q : Type*}

/-- The mean of query `q` over the rows. -/
def mean {K : Type*} [Field K] (φ : Q × X → K) (s : Fin n → X) (q : Q) : K :=
  (∑ i, φ (q, s i)) / n

/-- An exact sample mean agrees with the real mean used in probability bounds. -/
theorem mean_cast (φ : Q × X → ℚ) (s : Fin n → X) (q : Q) :
    (↑(mean φ s q) : ℝ) = mean (fun z => (φ z : ℝ)) s q := by
  simp [mean]

variable [MeasurableSpace X]

/-- The population mean of a query. -/
noncomputable def population (φ : Q × X → ℝ) (μ : Measure X) (q : Q) : ℝ := ∫ x, φ (q, x) ∂μ

theorem mean_measurable [MeasurableSpace Q] {φ : Q × X → ℝ} (hφ : Measurable φ) :
    Measurable fun a : (Fin n → X) × Q => mean φ a.1 a.2 :=
  (Finset.measurable_sum _ fun i _ => hφ.comp (measurable_snd.prodMk
    ((measurable_pi_apply i).comp measurable_fst))).div_const _

omit [MeasurableSpace X] in
theorem mean_mem {φ : Q × X → ℝ} (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (s : Fin n → X)
    (q : Q) : 0 ≤ mean φ s q ∧ mean φ s q ≤ 1 :=
  ⟨div_nonneg (Finset.sum_nonneg fun i _ => φ_nn _) (Nat.cast_nonneg n),
    div_le_one_of_le₀ ((Finset.sum_le_sum fun i _ => φ_le _).trans (by simp)) (Nat.cast_nonneg n)⟩

/-- **Hoeffding's inequality** for one fixed query with values in [0,1]. -/
theorem mean_far_le [MeasurableSpace Q] {φ : Q × X → ℝ} (hφ : Measurable φ)
    (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (μ : Measure X) [IsProbabilityMeasure μ]
    (q : Q) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => μ).real {s | ε ≤ |mean φ s q - population φ μ q|} ≤
      2 * Real.exp (-2 * n * ε ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine measureReal_le_one.trans ?_
    norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have side {f : X → ℝ} (hf : Measurable f) (f01 : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
      (Measure.pi fun _ : Fin n => μ).real {s | n * ε ≤ ∑ i, (f (s i) - ∫ x, f x ∂μ)} ≤
        Real.exp (-2 * n * ε ^ 2) := by
    have ind : iIndepFun (fun (i : Fin n) (s : Fin n → X) => f (s i) - ∫ x, f x ∂μ)
        (Measure.pi fun _ => μ) :=
      iIndepFun_pi (X := fun _ x => f x - ∫ x, f x ∂μ) fun i => (hf.sub_const _).aemeasurable
    have sub (i : Fin n) : HasSubgaussianMGF (fun s : Fin n → X => f (s i) - ∫ x, f x ∂μ)
        ((‖(1:ℝ) - 0‖₊ / 2) ^ 2) (Measure.pi fun _ => μ) := by
      have h := hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun _ : Fin n => μ) (a := 0) (b := 1)
        (X := fun s => f (s i)) (hf.comp (measurable_pi_apply i)).aemeasurable
        (.of_forall fun s => f01 (s i))
      have e := integral_map (μ := Measure.pi fun _ : Fin n => μ)
        (measurable_pi_apply i).aemeasurable (f := f) hf.aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : Fin n => μ) i).map_eq] at e
      rwa [← e] at h
    refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind (s := Finset.univ)
      (fun i _ => sub i) (by positivity)).trans_eq ?_
    congr 1
    simp
    field_simp
  have up := side (hφ.comp measurable_prodMk_left) fun x => ⟨φ_nn (q, x), φ_le (q, x)⟩
  have down := side (f := fun x => 1 - φ (q, x))
    (measurable_const.sub (hφ.comp measurable_prodMk_left))
    fun x => ⟨sub_nonneg.mpr (φ_le (q, x)), sub_le_self _ (φ_nn (q, x))⟩
  have int : Integrable (fun x => φ (q, x)) μ :=
    .of_bound (hφ.comp measurable_prodMk_left).aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (φ_nn _)]; exact φ_le _)
  have flip : ∫ x, (1 - φ (q, x)) ∂μ = 1 - population φ μ q := by
    rw [integral_sub (integrable_const 1) int]; simp [population]
  refine (measureReal_mono fun s hs => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add up down).trans_eq (two_mul _).symm))
  have total : ∑ i, φ (q, s i) = n * mean φ s q := by rw [mean]; field_simp
  simp only [Set.mem_union, Set.mem_setOf_eq, flip, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Function.comp_apply]
  change _ ≤ _ - n * population φ μ q ∨ _
  rw [total]
  rcases le_abs.mp (show ε ≤ |_| from hs) with h | h
  · left; linarith [mul_le_mul_of_nonneg_left h hn'.le]
  · right; linarith [mul_le_mul_of_nonneg_left h hn'.le]

end Lakatos
