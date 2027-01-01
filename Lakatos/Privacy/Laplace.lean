import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/- Laplace noise: its tails, and the cost of a shift. -/
namespace Lakatos
open MeasureTheory
open scoped ENNReal

/-- The Laplace law with scale `b` and mean zero. -/
noncomputable def laplace (b : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))

variable {b : ℝ}

/-- The noise has size `t` or more with chance `exp (-t / b)`. -/
theorem laplace_tail (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    laplace b {x | t ≤ |x|} = ENNReal.ofReal (Real.exp (-t / b)) := by
  have hS : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const measurable_norm
  let f : ℝ → ℝ := (Set.Ici t).indicator fun y => Real.exp (-b⁻¹ * y) / (2 * b)
  have neg : -b⁻¹ < 0 := by simpa using hb
  have half : IntegrableOn f (Set.Ioi 0) := by
    refine (Integrable.indicator ?_ measurableSet_Ici)
    exact (integrableOn_exp_mul_Ioi neg 0).div_const _
  have total : ∫ x, f |x| = Real.exp (-t / b) := by
    rw [integral_comp_abs, setIntegral_indicator measurableSet_Ici,
      setIntegral_congr_set (show (Set.Ioi 0 ∩ Set.Ici t : Set ℝ) =ᵐ[volume] Set.Ioi t from ?_),
      integral_div, integral_exp_mul_Ioi neg]
    · field_simp
    · have : (Set.Ioi 0 ∩ Set.Ici t : Set ℝ) =ᵐ[volume] (Set.Ici 0 ∩ Set.Ici t : Set ℝ) :=
        Ioi_ae_eq_Ici.inter (ae_eq_refl _)
      refine this.trans ?_
      rw [Set.Ici_inter_Ici, sup_eq_right.mpr ht]
      exact Ioi_ae_eq_Ici.symm
  have int : Integrable fun x => f |x| := by
    by_contra h
    rw [integral_undef h] at total
    exact (Real.exp_pos _).ne total
  rw [laplace, withDensity_apply _ hS, ← lintegral_indicator hS, ← total,
    ofReal_integral_eq_lintegral_ofReal int (.of_forall fun x =>
      Set.indicator_nonneg (fun _ _ => by positivity) _)]
  refine lintegral_congr fun x => ?_
  by_cases h : t ≤ |x|
  · rw [Set.indicator_of_mem (show x ∈ {x | t ≤ |x|} from h)]
    simp only [f]
    rw [Set.indicator_of_mem (show |x| ∈ Set.Ici t from h)]
    congr 3; ring
  · rw [Set.indicator_of_notMem (show x ∉ {x | t ≤ |x|} from h)]
    simp only [f]
    rw [Set.indicator_of_notMem (show |x| ∉ Set.Ici t from h), ENNReal.ofReal_zero]

theorem isProbabilityMeasure_laplace (hb : 0 < b) : IsProbabilityMeasure (laplace b) :=
  ⟨by simpa using laplace_tail hb le_rfl⟩

/-- **Shift.** Adding `c` to the noise costs at most the factor `exp (|c| / b)`. -/
theorem lintegral_laplace_le (hb : 0 < b) (c : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (x + c) ∂laplace b ≤ ENNReal.ofReal (Real.exp (|c| / b)) * ∫⁻ x, f x ∂laplace b := by
  have hd : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) := by
    fun_prop
  rw [laplace, lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hd hf, ← lintegral_const_mul _ (hd.mul hf),
    ← lintegral_add_right_eq_self (fun x => ENNReal.ofReal _ * _) c]
  refine lintegral_mono fun x => ?_
  simp only [Pi.mul_apply, ← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_div_assoc, ← Real.exp_add]
  gcongr
  rw [← add_div]
  gcongr
  linarith [abs_add_le x c]

/-- The same for events. If `S` shifted by `c` lies in `S'`, then `S` is at most
the factor `exp (|c| / b)` more likely than `S'`. -/
theorem laplace_le (hb : 0 < b) (c : ℝ) {S S' : Set ℝ} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') (sub : ∀ x ∈ S, x + c ∈ S') :
    laplace b S ≤ ENNReal.ofReal (Real.exp (|c| / b)) * laplace b S' := by
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS']
  refine (lintegral_mono fun x => ?_).trans
    (lintegral_laplace_le hb c (measurable_one.indicator hS'))
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (sub x h)]; rfl
  · rw [Set.indicator_of_notMem h]; exact zero_le

end Lakatos
