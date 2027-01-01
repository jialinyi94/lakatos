import Lakatos.Privacy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/- A statistic chosen by a private mechanism is close to its population mean.
The rows are independent draws from one population. -/
namespace Lakatos.Private
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

variable {n : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

section Swap
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Drawing one row again does not change the law of the table. -/
theorem lintegral_redraw (i : Fin n) {F : (Fin n → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, ∫⁻ a, F (update s i a) ∂μ ∂Measure.pi (fun _ => μ) =
      ∫⁻ s, F s ∂Measure.pi fun _ => μ := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨a₀⟩⟩
  · exact (IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)).elim
  have up : Measurable fun p : (Fin n → X) × X => update p.1 i p.2 := measurable_update'
  have hG : Measurable fun s => ∫⁻ a, F (update s i a) ∂μ := (hF.comp up).lintegral_prod_right'
  rw [lintegral_eq_lmarginal_univ (fun _ => a₀), lintegral_eq_lmarginal_univ (fun _ => a₀),
    lmarginal_erase' _ hG (Finset.mem_univ i), lmarginal_erase' _ hF (Finset.mem_univ i)]
  congr 2
  ext s
  simp

/-- Exchange a row with a fresh draw. The pair of table and draw keeps its law. -/
theorem swap_row (i : Fin n) : MeasurePreserving
    (fun p : (Fin n → X) × X => (update p.1 i p.2, p.1 i))
    ((Measure.pi fun _ => μ).prod μ) ((Measure.pi fun _ => μ).prod μ) := by
  have up : Measurable fun p : (Fin n → X) × X => update p.1 i p.2 := measurable_update'
  have hT : Measurable fun p : (Fin n → X) × X => (update p.1 i p.2, p.1 i) :=
    up.prodMk ((measurable_pi_apply i).comp measurable_fst)
  refine ⟨hT, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hT,
    lintegral_prod (fun p => F (update p.1 i p.2, p.1 i)) (hF.comp hT).aemeasurable,
    lintegral_prod _ hF.aemeasurable]
  have h1 : Measurable fun s : Fin n → X => ∫⁻ a, F (update s i a, s i) ∂μ :=
    (hF.comp hT).lintegral_prod_right'
  have h2 : Measurable fun s : Fin n → X => ∫⁻ a, F (s, a) ∂μ := hF.lintegral_prod_right'
  rw [← lintegral_redraw μ i h1, ← lintegral_redraw μ i h2]
  refine lintegral_congr fun s => ?_
  simp only [update_idem, update_self]
  rw [lintegral_lintegral_swap]
  exact (hF.comp ((up.comp (measurable_const.prodMk measurable_snd)).prodMk
    measurable_fst)).aemeasurable

end Swap

/-- Two privacy inequalities, one for a statistic and one for its complement,
bound the excess by half of `a`. -/
private theorem excess {a A B C δ : ℝ} (ha : 0 < a) (ha' : a < 2) (hc : 0 ≤ C) (hδ : 0 ≤ δ)
    (h : A ≤ Real.exp a * B + δ) (k : C - B ≤ Real.exp a * (C - A) + δ) :
    A - B - a / 2 * C ≤ δ := by
  have he := (lt_div_iff₀ (show 0 < 2 - a by linarith)).mp (Real.exp_lt_two_add_div_two_sub ha ha')
  have hz : 1 ≤ Real.exp a := Real.one_le_exp ha.le
  apply le_of_mul_le_mul_left _ (show 0 < 1 + Real.exp a by linarith)
  linarith only [h, k, mul_le_mul_of_nonneg_right he.le hc, mul_le_mul_of_nonneg_right hz hδ]

/-- One step of a capped exponential. -/
private theorem clip {a t z x : ℝ} (ha : a ≤ 1) (ht : 0 < t) (ht' : t ≤ a / 4) (hz : |z| ≤ 1)
    (hx : 0 ≤ x) : min 1 (x * Real.exp (t * (z - 3 * a / 4))) ≤
      min 1 x + t * (((if x < 1 then x else 0) * Real.exp (-(3 * t * a / 4))) * (z - a / 2)) := by
  have step : Real.exp (t * (z - 3 * a / 4)) ≤
      1 + t * Real.exp (-(3 * t * a / 4)) * (z - a / 2) := by
    have hab : |t * z| ≤ t := by
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left hz ht.le).trans_eq (mul_one t)
    have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hab.trans (by linarith)))
    have ht2 : (t * z) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs (t * z)]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have g : Real.exp (t * z) ≤ Real.exp (3 * t * a / 4) + t * (z - a / 2) := by
      linarith only [he, ht2, mul_le_mul_of_nonneg_left ht' ht.le,
        Real.add_one_le_exp (3 * t * a / 4)]
    rw [show t * (z - 3 * a / 4) = t * z - 3 * t * a / 4 by ring, Real.exp_sub, Real.exp_neg,
      div_le_iff₀ (Real.exp_pos _)]
    field_simp
    ring_nf at g ⊢
    linarith only [g]
  by_cases h : x < 1
  · rw [if_pos h, min_eq_right h.le]
    refine (min_le_right _ _).trans ?_
    linarith only [mul_le_mul_of_nonneg_left step hx]
  · rw [if_neg h, min_eq_left (le_of_not_gt h)]
    simp

section Drift
variable {μ : Measure X} [IsProbabilityMeasure μ] {K : Kernel (Fin n → X) Y} [IsMarkovKernel K]
  {a : ℝ} {δ : ℝ≥0∞} {i : Fin n}

/-- The chosen statistic read at the row itself, against its population mean. The
weight `f` does not look at row `i`. -/
private theorem row_le (h : Private K a δ) {f : (Fin n → X) × Y → ℝ≥0∞} (hf : Measurable f)
    (f_le : ∀ p, f p ≤ 1) (blind : ∀ s x y, f (update s i x, y) = f (s, y))
    {g : Y × X → ℝ≥0∞} (hg : Measurable g) (g_le : ∀ p, g p ≤ 1) :
    (∫⁻ p, f p * g (p.2, p.1 i) ∂(Measure.pi fun _ => μ) ⊗ₘ K ≤
      ENNReal.ofReal (Real.exp a) *
        ∫⁻ p, f p * ∫⁻ x, g (p.2, x) ∂μ ∂(Measure.pi fun _ => μ) ⊗ₘ K + δ) ∧
    (∫⁻ p, f p * ∫⁻ x, g (p.2, x) ∂μ ∂(Measure.pi fun _ => μ) ⊗ₘ K ≤
      ENNReal.ofReal (Real.exp a) *
        ∫⁻ p, f p * g (p.2, p.1 i) ∂(Measure.pi fun _ => μ) ⊗ₘ K + δ) := by
  set S := Measure.pi fun _ : Fin n => μ
  set c := ENNReal.ofReal (Real.exp a)
  -- the value for a table `s` when the statistic is read at the point `x`
  let G (r : (Fin n → X) × X) : ℝ≥0∞ := ∫⁻ y, f (r.1, y) * g (y, r.2) ∂K r.1
  have hin : Measurable fun z : ((Fin n → X) × X) × Y => f (z.1.1, z.2) * g (z.2, z.1.2) :=
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hg.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hG : Measurable G :=
    Measurable.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst) hin
  have own : ∫⁻ p, f p * g (p.2, p.1 i) ∂S ⊗ₘ K = ∫⁻ r, G (r.1, r.1 i) ∂S.prod μ := by
    have hm : Measurable fun p : (Fin n → X) × Y => f p * g (p.2, p.1 i) :=
      hf.mul (hg.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))
    have hr : Measurable fun r : (Fin n → X) × X => G (r.1, r.1 i) :=
      hG.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_fst))
    rw [Measure.lintegral_compProd hm, lintegral_prod _ hr.aemeasurable]
    exact lintegral_congr fun s => by simp [G]
  have mean : ∫⁻ p, f p * ∫⁻ x, g (p.2, x) ∂μ ∂S ⊗ₘ K = ∫⁻ r, G r ∂S.prod μ := by
    have hm : Measurable fun p : (Fin n → X) × Y => f p * ∫⁻ x, g (p.2, x) ∂μ :=
      hf.mul (hg.lintegral_prod_right'.comp measurable_snd)
    rw [Measure.lintegral_compProd hm, lintegral_prod _ hG.aemeasurable]
    refine lintegral_congr fun s => ?_
    have hs : Measurable fun z : X × Y => f (s, z.2) * g (z.2, z.1) :=
      hin.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    refine Eq.trans ?_ (lintegral_lintegral_swap (μ := μ) (ν := K s)
      (f := fun x y => f (s, y) * g (y, x)) hs.aemeasurable).symm
    exact lintegral_congr fun y => (lintegral_const_mul _ (hg.comp measurable_prodMk_left)).symm
  have swap := (swap_row μ i).lintegral_comp hG
  have test (s : Fin n → X) (x : X) : Measurable fun y => f (s, y) * g (y, x) :=
    (hf.comp measurable_prodMk_left).mul (hg.comp (measurable_id.prodMk measurable_const))
  have test_le (s : Fin n → X) (x : X) (y : Y) : f (s, y) * g (y, x) ≤ 1 :=
    mul_le_one' (f_le _) (g_le _)
  have same (s : Fin n → X) (x : X) : G (update s i x, s i) =
      ∫⁻ y, f (s, y) * g (y, s i) ∂K (update s i x) := by simp only [G, blind]
  have hT : Measurable fun r : (Fin n → X) × X => G (update r.1 i r.2, r.1 i) :=
    hG.comp (swap_row μ i).measurable
  have hO : Measurable fun r : (Fin n → X) × X => G (r.1, r.1 i) :=
    hG.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_fst))
  rw [own, mean, ← swap]
  constructor
  · calc _ ≤ ∫⁻ r, (c * G (update r.1 i r.2, r.1 i) + δ) ∂S.prod μ := lintegral_mono fun r => by
          rw [same]; exact h.lintegral_le r.1 i r.2 (test _ _) (test_le _ _)
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hT]; simp; rfl
  · calc _ ≤ ∫⁻ r, (c * G (r.1, r.1 i) + δ) ∂S.prod μ := lintegral_mono fun r => by
          rw [same]
          simpa using h.lintegral_le (update r.1 i r.2) i (r.1 i) (test r.1 (r.1 i)) (test_le _ _)
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hO]; simp

/-- A weight that does not look at row `i` cannot pick up, on average, more than
`a / 2` above the population mean at row `i`, apart from `δ`. -/
private theorem drift_le {δ : ℝ} (hδ : 0 ≤ δ) (h : Private K a (ENNReal.ofReal δ)) (ha : 0 < a)
    (ha' : a < 2) {f : (Fin n → X) × Y → ℝ} (hf : Measurable f) (f_nn : ∀ p, 0 ≤ f p)
    (f_le : ∀ p, f p ≤ 1) (blind : ∀ s x y, f (update s i x, y) = f (s, y))
    {q : Y × X → ℝ} (hq : Measurable q) (q_nn : ∀ p, 0 ≤ q p) (q_le : ∀ p, q p ≤ 1) :
    ∫ p, f p * (q (p.2, p.1 i) - ∫ x, q (p.2, x) ∂μ - a / 2) ∂(Measure.pi fun _ => μ) ⊗ₘ K ≤ δ := by
  set J := (Measure.pi fun _ : Fin n => μ) ⊗ₘ K
  let e (y : Y) : ℝ := ∫ x, q (y, x) ∂μ
  have he : Measurable e :=
    (StronglyMeasurable.integral_prod_right' (ν := μ) hq.stronglyMeasurable).measurable
  have slice (y : Y) : Integrable (fun x => q (y, x)) μ :=
    .of_bound (hq.comp measurable_prodMk_left).aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (q_nn _)]; exact q_le _)
  have e_nn (y : Y) : 0 ≤ e y := integral_nonneg fun x => q_nn _
  have e_le (y : Y) : e y ≤ 1 :=
    (integral_mono (slice y) (integrable_const 1) fun x => q_le _).trans (by simp)
  have hrow : Measurable fun p : (Fin n → X) × Y => q (p.2, p.1 i) :=
    hq.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have int {r : (Fin n → X) × Y → ℝ} (hr : Measurable r) (r0 : ∀ p, 0 ≤ r p) (r1 : ∀ p, r p ≤ 1) :
      Integrable (fun p => f p * r p) J :=
    .of_bound (hf.mul hr).aestronglyMeasurable 1 (.of_forall fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (f_nn p) (r0 p))]
      exact mul_le_one₀ (f_le p) (r0 p) (r1 p))
  have i3 : Integrable f J :=
    .of_bound hf.aestronglyMeasurable 1
      (.of_forall fun p => by rw [Real.norm_of_nonneg (f_nn p)]; exact f_le p)
  have cast {r : (Fin n → X) × Y → ℝ} (hr : Measurable r) (r0 : ∀ p, 0 ≤ r p) (r1 : ∀ p, r p ≤ 1) :
      ∫⁻ p, ENNReal.ofReal (f p) * ENNReal.ofReal (r p) ∂J =
        ENNReal.ofReal (∫ p, f p * r p ∂J) := by
    rw [ofReal_integral_eq_lintegral_ofReal (int hr r0 r1)
      (.of_forall fun p => mul_nonneg (f_nn p) (r0 p))]
    exact lintegral_congr fun p => (ENNReal.ofReal_mul (f_nn p)).symm
  have real {u v : ℝ} (hv : 0 ≤ v) (k : ENNReal.ofReal u ≤
      ENNReal.ofReal (Real.exp a) * ENNReal.ofReal v + ENNReal.ofReal δ) :
      u ≤ Real.exp a * v + δ := by
    rwa [← ENNReal.ofReal_mul (Real.exp_pos a).le, ← ENNReal.ofReal_add (by positivity) hδ,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
  have f_le' (p : (Fin n → X) × Y) : ENNReal.ofReal (f p) ≤ 1 := ENNReal.ofReal_le_one.mpr (f_le p)
  have one := (row_le (μ := μ) (i := i) h hf.ennreal_ofReal f_le' (fun s x y => by rw [blind])
    hq.ennreal_ofReal fun p => ENNReal.ofReal_le_one.mpr (q_le p)).1
  have hq' : Measurable fun p => 1 - q p := measurable_const.sub hq
  have two := (row_le (μ := μ) (i := i) h hf.ennreal_ofReal f_le' (fun s x y => by rw [blind])
    hq'.ennreal_ofReal fun p => ENNReal.ofReal_le_one.mpr (by linarith [q_nn p])).2
  have m1 (y : Y) : ∫⁻ x, ENNReal.ofReal (q (y, x)) ∂μ = ENNReal.ofReal (e y) :=
    (ofReal_integral_eq_lintegral_ofReal (slice y) (.of_forall fun x => q_nn _)).symm
  have m2 (y : Y) : ∫⁻ x, ENNReal.ofReal (1 - q (y, x)) ∂μ = ENNReal.ofReal (1 - e y) := by
    have h1 : ∫ x, (1 - q (y, x)) ∂μ = 1 - e y := by
      rw [integral_sub (integrable_const 1) (slice y)]; simp [e]
    rw [← h1]
    exact (ofReal_integral_eq_lintegral_ofReal (f := fun x => 1 - q (y, x))
      ((integrable_const 1).sub (slice y)) (.of_forall fun x => sub_nonneg.mpr (q_le _))).symm
  have he' : Measurable fun p : (Fin n → X) × Y => e p.2 := he.comp measurable_snd
  have sub_int {r : (Fin n → X) × Y → ℝ} (hr : Measurable r) (r0 : ∀ p, 0 ≤ r p)
      (r1 : ∀ p, r p ≤ 1) :
      ∫ p, f p * (1 - r p) ∂J = ∫ p, f p ∂J - ∫ p, f p * r p ∂J := by
    rw [← integral_sub i3 (int hr r0 r1)]
    exact integral_congr_ae (.of_forall fun p => by ring)
  simp only [m1] at one
  simp only [m2] at two
  rw [cast hrow (fun _ => q_nn _) (fun _ => q_le _),
    cast he' (fun _ => e_nn _) fun _ => e_le _] at one
  have hrow' : Measurable fun p : (Fin n → X) × Y => 1 - q (p.2, p.1 i) := measurable_const.sub hrow
  have he'' : Measurable fun p : (Fin n → X) × Y => 1 - e p.2 := measurable_const.sub he'
  rw [cast hrow' (fun _ => sub_nonneg.mpr (q_le _)) fun _ => sub_le_self _ (q_nn _),
    cast he'' (fun _ => sub_nonneg.mpr (e_le _)) fun _ => sub_le_self _ (e_nn _),
    sub_int hrow (fun _ => q_nn _) (fun _ => q_le _),
    sub_int he' (fun _ => e_nn _) fun _ => e_le _] at two
  have le_all {r : (Fin n → X) × Y → ℝ} (hr : Measurable r) (r0 : ∀ p, 0 ≤ r p)
      (r1 : ∀ p, r p ≤ 1) :
      ∫ p, f p * r p ∂J ≤ ∫ p, f p ∂J :=
    integral_mono (int hr r0 r1) i3 fun p => mul_le_of_le_one_right (f_nn p) (r1 p)
  have final := excess ha ha' (integral_nonneg f_nn) hδ
    (real (integral_nonneg fun p => mul_nonneg (f_nn p) (e_nn _)) one)
    (real (sub_nonneg.mpr (le_all hrow (fun _ => q_nn _) fun _ => q_le _)) two)
  refine le_trans (le_of_eq ?_) final
  have i1 := int hrow (fun _ => q_nn _) fun _ => q_le _
  have i2 := int he' (fun _ => e_nn _) fun _ => e_le _
  have i12 : Integrable (fun p => f p * q (p.2, p.1 i) - f p * e p.2) J := i1.sub i2
  rw [← integral_sub i1 i2, ← integral_const_mul, ← integral_sub i12 (i3.const_mul _)]
  exact integral_congr_ae (.of_forall fun p => by simp only [e]; ring)

/-- **One side.** A statistic with values in [0,1] is chosen by a private
mechanism. Its mean over the rows exceeds its population mean by `a` with chance
at most `b / 2`. -/
theorem upper_le {a b δ : ℝ} (hδ : 0 ≤ δ) (h : Private K a (ENNReal.ofReal δ)) (ha : 0 < a)
    (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (size : 16 * Real.log (4 / b) ≤ n * a ^ 2)
    (small : 4 * Real.log (4 / b) / a * δ ≤ b / 4)
    {q : Y × X → ℝ} (hq : Measurable q) (q_nn : ∀ p, 0 ≤ q p) (q_le : ∀ p, q p ≤ 1) :
    ((Measure.pi fun _ : Fin n => μ) ⊗ₘ K).real
      {p | n * a ≤ ∑ i, (q (p.2, p.1 i) - ∫ x, q (p.2, x) ∂μ)} ≤ b / 2 := by
  set J := (Measure.pi fun _ : Fin n => μ) ⊗ₘ K
  let e (y : Y) : ℝ := ∫ x, q (y, x) ∂μ
  have he : Measurable e :=
    (StronglyMeasurable.integral_prod_right' (ν := μ) hq.stronglyMeasurable).measurable
  have slice (y : Y) : Integrable (fun x => q (y, x)) μ :=
    .of_bound (hq.comp measurable_prodMk_left).aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (q_nn _)]; exact q_le _)
  have e_nn (y : Y) : 0 ≤ e y := integral_nonneg fun x => q_nn _
  have e_le (y : Y) : e y ≤ 1 :=
    (integral_mono (slice y) (integrable_const 1) fun x => q_le _).trans (by simp)
  let Z (i : Fin n) (p : (Fin n → X) × Y) : ℝ := q (p.2, p.1 i) - e p.2
  have hZ (i : Fin n) : Measurable (Z i) :=
    (hq.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).sub
      (he.comp measurable_snd)
  have Z_abs (i : Fin n) (p) : |Z i p| ≤ 1 := abs_le.mpr
    ⟨by linarith [q_nn (p.2, p.1 i), e_le p.2], by linarith [q_le (p.2, p.1 i), e_nn p.2]⟩
  set H := Real.log (4 / b)
  have hH : 0 < H := Real.log_pos (by rw [lt_div_iff₀ hb]; linarith)
  have hn : 0 < (n : ℝ) := by
    by_contra h0
    have : (n : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg n)
    rw [this] at size; linarith
  let t := 4 * H / (n * a)
  have ht : 0 < t := by positivity
  have ht' : t ≤ a / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith [size]
  let W (k : ℕ) (p : (Fin n → X) × Y) : ℝ :=
    b / 4 * Real.exp (t * (∑ i with i.val < k, Z i p - 3 * k * a / 4))
  have hW (k : ℕ) : Measurable (W k) :=
    (((Finset.measurable_sum _ fun i _ => hZ i).sub_const _).const_mul t).exp.const_mul _
  have W_nn (k : ℕ) (p) : 0 ≤ W k p := by positivity
  let V (k : ℕ) (p : (Fin n → X) × Y) : ℝ := min 1 (W k p)
  have hV (k : ℕ) : Measurable (V k) := measurable_const.min (hW k)
  have V_int (k : ℕ) : Integrable (V k) J := .of_bound (hV k).aestronglyMeasurable 1
    (.of_forall fun p => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (W_nn k p))]; exact min_le_left _ _)
  have sumstep {k : ℕ} (hk : k < n) (p) : ∑ i with i.val < k + 1, Z i p =
      ∑ i with i.val < k, Z i p + Z ⟨k, hk⟩ p := by
    rw [show (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k) by
        ext i; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]
  let F (k : ℕ) (p : (Fin n → X) × Y) : ℝ :=
    (if W k p < 1 then W k p else 0) * Real.exp (-(3 * t * a / 4))
  have hF (k : ℕ) : Measurable (F k) :=
    (Measurable.ite (measurableSet_lt (hW k) measurable_const) (hW k) measurable_const).mul_const _
  have F_nn (k : ℕ) (p) : 0 ≤ F k p := by
    have := W_nn k p
    positivity
  have F_le (k : ℕ) (p) : F k p ≤ 1 := by
    refine mul_le_one₀ ?_ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ 3 * t * a / 4 := by positivity
      linarith))
    split_ifs with hw
    exacts [hw.le, zero_le_one]
  have blind {k : ℕ} (hk : k < n) (s x y) : F k (update s ⟨k, hk⟩ x, y) = F k (s, y) := by
    have : W k (update s ⟨k, hk⟩ x, y) = W k (s, y) := by
      simp only [W, Z]
      congr 4
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [update_of_ne (fun e => by simp [e] at hi)]
    simp only [F, this]
  have step {k : ℕ} (hk : k < n) : ∫ p, V (k+1) p ∂J ≤ ∫ p, V k p ∂J + t * δ := by
    have d := drift_le (μ := μ) (i := ⟨k, hk⟩) hδ h ha (by linarith) (hF k) (F_nn k) (F_le k)
      (blind hk) hq q_nn q_le
    have gi : Integrable (fun p => F k p * (Z ⟨k, hk⟩ p - a / 2)) J :=
      .of_bound ((hF k).mul ((hZ _).sub_const _)).aestronglyMeasurable 2 (.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (F_nn k p)]
        have h1 : |Z ⟨k, hk⟩ p - a / 2| ≤ 2 := by
          have := abs_le.mp (Z_abs ⟨k, hk⟩ p)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact (mul_le_mul (F_le k p) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    calc ∫ p, V (k+1) p ∂J ≤ ∫ p, (V k p + t * (F k p * (Z ⟨k, hk⟩ p - a / 2))) ∂J := by
          refine integral_mono (V_int _) ((V_int k).add (gi.const_mul t)) fun p => ?_
          have c := clip ha' ht ht' (Z_abs ⟨k, hk⟩ p) (W_nn k p)
          have w : W (k+1) p = W k p * Real.exp (t * (Z ⟨k, hk⟩ p - 3 * a / 4)) := by
            simp only [W, sumstep hk, mul_assoc, ← Real.exp_add]
            congr 2; push_cast; ring
          simp only [V, w]
          exact c
      _ = ∫ p, V k p ∂J + t * ∫ p, F k p * (Z ⟨k, hk⟩ p - a / 2) ∂J := by
          rw [integral_add (V_int k) (gi.const_mul t), integral_const_mul]
      _ ≤ _ := by gcongr
  have all {k : ℕ} (hk : k ≤ n) : ∫ p, V k p ∂J ≤ b / 4 + k * (t * δ) := by
    induction k with
    | zero =>
      refine (integral_mono (V_int 0) (integrable_const (b / 4)) fun p => ?_).trans (by simp)
      exact (min_le_right _ _).trans_eq (by simp [W])
    | succ k ih =>
      refine (step hk).trans ?_
      push_cast
      linarith [ih (Nat.le_of_succ_le hk)]
  have hit : ({p | n * a ≤ ∑ i, Z i p} : Set ((Fin n → X) × Y)).indicator
      (fun _ => (1:ℝ)) ≤ V n := by
    intro p
    by_cases hp : n * a ≤ ∑ i, Z i p
    · rw [Set.indicator_of_mem (show p ∈ {p | n * a ≤ ∑ i, Z i p} from hp)]
      refine le_min le_rfl ?_
      have e1 : Real.exp H = 4 / b := Real.exp_log (by positivity)
      have e2 : H ≤ t * (∑ i with i.val < n, Z i p - 3 * n * a / 4) := by
        rw [Finset.filter_true_of_mem fun i _ => i.isLt]
        calc H = t * (n * a / 4) := by simp only [t]; field_simp
          _ ≤ _ := by gcongr; linarith
      calc (1:ℝ) = b / 4 * Real.exp H := by rw [e1]; field_simp
        _ ≤ _ := by simp only [W]; gcongr
    · rw [Set.indicator_of_notMem (show p ∉ {p | n * a ≤ ∑ i, Z i p} from hp)]
      exact le_min zero_le_one (W_nn n p)
  have hS : MeasurableSet {p | n * a ≤ ∑ i, Z i p} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => hZ i)
  calc J.real {p | n * a ≤ ∑ i, Z i p}
      = ∫ p, ({p | n * a ≤ ∑ i, Z i p} : Set _).indicator (fun _ => (1:ℝ)) p ∂J := by
        rw [integral_indicator_const _ hS]; simp
    _ ≤ ∫ p, V n p ∂J := integral_mono ((integrable_const 1).indicator hS) (V_int n) hit
    _ ≤ b / 4 + n * (t * δ) := all le_rfl
    _ = b / 4 + 4 * H / a * δ := by simp only [t]; field_simp
    _ ≤ b / 2 := by linarith

/-- **Privacy gives generalization.** The rows are independent draws from `μ`. A
mechanism that is private with parameters `a` and `δ` chooses a statistic with
values in [0,1]. The mean of the statistic over the rows differs from its
population mean by `a` or more with chance at most `b`. -/
theorem mean_le {a b δ : ℝ} (hδ : 0 ≤ δ) (h : Private K a (ENNReal.ofReal δ)) (ha : 0 < a)
    (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (size : 16 * Real.log (4 / b) ≤ n * a ^ 2)
    (small : 4 * Real.log (4 / b) / a * δ ≤ b / 4)
    {q : Y × X → ℝ} (hq : Measurable q) (q_nn : ∀ p, 0 ≤ q p) (q_le : ∀ p, q p ≤ 1) :
    ((Measure.pi fun _ : Fin n => μ) ⊗ₘ K).real
      {p | a ≤ |(∑ i, q (p.2, p.1 i)) / n - ∫ x, q (p.2, x) ∂μ|} ≤ b := by
  have hn : 0 < (n : ℝ) := by
    have : 0 < Real.log (4 / b) := Real.log_pos (by rw [lt_div_iff₀ hb]; linarith)
    by_contra h0
    rw [le_antisymm (not_lt.mp h0) (Nat.cast_nonneg n)] at size; linarith
  have up := upper_le (μ := μ) hδ h ha ha' hb hb' size small hq q_nn q_le
  have down := upper_le (μ := μ) hδ h ha ha' hb hb' size small (q := fun p => 1 - q p)
    (measurable_const.sub hq) (fun p => sub_nonneg.mpr (q_le p)) fun p => sub_le_self _ (q_nn p)
  refine (measureReal_mono (fun p hp => ?_)).trans ((measureReal_union_le _ _).trans
    ((add_le_add up down).trans_eq (add_halves b)))
  have slice : Integrable (fun x => q (p.2, x)) μ :=
    .of_bound (hq.comp measurable_prodMk_left).aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (q_nn _)]; exact q_le _)
  have flip : ∫ x, (1 - q (p.2, x)) ∂μ = 1 - ∫ x, q (p.2, x) ∂μ := by
    rw [integral_sub (integrable_const 1) slice]; simp
  simp only [Set.mem_union, Set.mem_setOf_eq, flip, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases le_abs.mp (show a ≤ |_| from hp) with hp | hp
  · left
    have := mul_le_mul_of_nonneg_left hp hn.le
    rw [mul_sub, mul_div_cancel₀ _ hn.ne'] at this
    exact this
  · right
    have := mul_le_mul_of_nonneg_left hp hn.le
    rw [mul_neg, mul_sub, mul_div_cancel₀ _ hn.ne'] at this
    linarith

end Drift
end Lakatos.Private
