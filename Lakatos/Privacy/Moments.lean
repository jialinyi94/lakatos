import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/- Two laws whose chances agree up to a factor `exp u` are closer than that on
average. Averages of a function then compare with a factor of order `exp (u^2)`.
Such factors multiply over many steps, and together they give approximate privacy. -/
namespace Lakatos
open MeasureTheory
open scoped ENNReal

variable {Y : Type*} [MeasurableSpace Y] {P Q : Measure Y}

/-- Chances under `P` are at most the factor `exp u` above those under `Q`. -/
def Within (u : ℝ) (P Q : Measure Y) : Prop :=
  ∀ E, MeasurableSet E → P E ≤ ENNReal.ofReal (Real.exp u) * Q E

/-- The second moment of a variable with values between `exp (-w)` and `exp w`. -/
theorem square_le [IsProbabilityMeasure Q] {w : ℝ} {x : Y → ℝ} (hx : Measurable x)
    (low : ∀ᵐ y ∂Q, Real.exp (-w) ≤ x y) (high : ∀ᵐ y ∂Q, x y ≤ Real.exp w) :
    ∫ y, x y ^ 2 ∂Q ≤ Real.exp (w ^ 2) * (∫ y, x y ∂Q) ^ 2 := by
  have bound : ∀ᵐ y ∂Q, ‖x y‖ ≤ Real.exp w := by
    filter_upwards [low, high] with y h1 h2
    rwa [Real.norm_of_nonneg ((Real.exp_pos _).le.trans h1)]
  have i1 : Integrable x Q := .of_bound hx.aestronglyMeasurable _ bound
  have i2 : Integrable (fun y => x y ^ 2) Q := .of_bound (hx.pow_const 2).aestronglyMeasurable
    (Real.exp w ^ 2) (by
      filter_upwards [bound] with y h
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h 2)
  have first : ∫ y, x y ^ 2 ∂Q ≤ 2 * Real.cosh w * (∫ y, x y ∂Q) - 1 := by
    have : ∫ y, x y ^ 2 ∂Q ≤ ∫ y, (2 * Real.cosh w * x y - 1) ∂Q := by
      refine integral_mono_ae i2 ((i1.const_mul _).sub (integrable_const 1)) ?_
      filter_upwards [low, high] with y h1 h2
      have := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have e : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
      simp only [Real.cosh_eq]
      linarith [this, e]
    rwa [integral_sub (i1.const_mul _) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul] at this
  have second : Real.cosh w ^ 2 ≤ Real.exp (w ^ 2) := by
    refine (pow_le_pow_left₀ (Real.cosh_pos w).le (Real.cosh_le_exp_half_sq w) 2).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc _ ≤ _ := first
    _ ≤ Real.cosh w ^ 2 * (∫ y, x y ∂Q) ^ 2 := by
        linarith [sq_nonneg (Real.cosh w * (∫ y, x y ∂Q) - 1)]
    _ ≤ _ := by gcongr

/-- The moments of the density of `P` with respect to `Q`. -/
theorem moment_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {u : ℝ} (h : Within u P Q)
    (h' : Within u Q P) (j : ℕ) : ∫⁻ y, P.rnDeriv Q y ^ (2 ^ j) ∂Q ≤
      ENNReal.ofReal (Real.exp (2 ^ j * (2 ^ j - 1) * u ^ 2 / 2)) := by
  have ac : P ≪ Q := Measure.AbsolutelyContinuous.mk fun E hE h0 => by
    simpa [h0] using h E hE
  have high : ∀ᵐ y ∂Q, P.rnDeriv Q y ≤ ENNReal.ofReal (Real.exp u) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ => by
        rw [Measure.setLIntegral_rnDeriv ac, setLIntegral_const]; exact h s hs
  have low : ∀ᵐ y ∂Q, ENNReal.ofReal (Real.exp (-u)) ≤ P.rnDeriv Q y :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ => by
      rw [Measure.setLIntegral_rnDeriv ac, setLIntegral_const]
      calc _ ≤ ENNReal.ofReal (Real.exp (-u)) * (ENNReal.ofReal (Real.exp u) * P s) := by
            gcongr; exact h' s hs
        _ = P s := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  let r (y : Y) : ℝ := (P.rnDeriv Q y).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have high' : ∀ᵐ y ∂Q, r y ≤ Real.exp u := by
    filter_upwards [high] with y hy
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hy
  have low' : ∀ᵐ y ∂Q, Real.exp (-u) ≤ r y := by
    filter_upwards [low, high] with y hy hy'
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy')).mp hy
  have main (j : ℕ) : ∫ y, r y ^ (2 ^ j) ∂Q ≤ Real.exp (2 ^ j * (2 ^ j - 1) * u ^ 2 / 2) := by
    induction j with
    | zero => simp [r, Measure.integral_toReal_rnDeriv ac]
    | succ j ih =>
      have step := square_le (Q := Q) (w := 2 ^ j * u) (hr.pow_const (2 ^ j))
        (by
          filter_upwards [low'] with y hy
          refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le hy _)
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
        (by
          filter_upwards [low', high'] with y hy hy'
          refine (pow_le_pow_left₀ ((Real.exp_pos _).le.trans hy) hy' _).trans_eq ?_
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
      calc ∫ y, r y ^ (2 ^ (j+1)) ∂Q = ∫ y, (r y ^ (2 ^ j)) ^ 2 ∂Q := by
            refine integral_congr_ae (.of_forall fun y => ?_)
            simp only [← pow_mul]; rw [pow_succ 2 j]
        _ ≤ _ := step
        _ ≤ Real.exp ((2 ^ j * u) ^ 2) * Real.exp (2 ^ j * (2 ^ j - 1) * u ^ 2 / 2) ^ 2 := by
            gcongr
        _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have int : Integrable (fun y => r y ^ (2 ^ j)) Q :=
    .of_bound (hr.pow_const _).aestronglyMeasurable (Real.exp u ^ (2 ^ j)) (by
      filter_upwards [high'] with y hy
      rw [norm_pow, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hy _)
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (main j))
  rw [ofReal_integral_eq_lintegral_ofReal int
    (.of_forall fun y => pow_nonneg ENNReal.toReal_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [high] with y hy
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy)]

/-- **Averages compare.** Here `p` is a power of 2, and `q` is its conjugate. -/
theorem average_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {u : ℝ} (h : Within u P Q)
    (h' : Within u Q P) {j : ℕ} {q : ℝ} (hq : (2 ^ j : ℝ).HolderConjugate q) {f : Y → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y, f y ∂P ≤
      ENNReal.ofReal (Real.exp ((2 ^ j - 1) * u ^ 2 / 2)) * (∫⁻ y, f y ^ q ∂Q) ^ (1 / q) := by
  have ac : P ≪ Q := Measure.AbsolutelyContinuous.mk fun E hE h0 => by
    simpa [h0] using h E hE
  have hr := Measure.measurable_rnDeriv P Q
  calc ∫⁻ y, f y ∂P = ∫⁻ y, (P.rnDeriv Q * f) y ∂Q := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P Q ac]
        exact lintegral_withDensity_eq_lintegral_mul _ hr hf
    _ ≤ (∫⁻ y, P.rnDeriv Q y ^ (2 ^ j : ℝ) ∂Q) ^ (1 / (2 ^ j : ℝ)) *
          (∫⁻ y, f y ^ q ∂Q) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq Q hq hr.aemeasurable hf.aemeasurable
    _ ≤ _ := by
        gcongr
        have m := moment_le h h' j
        have e : ∫⁻ y, P.rnDeriv Q y ^ (2 ^ j : ℝ) ∂Q = ∫⁻ y, P.rnDeriv Q y ^ (2 ^ j) ∂Q :=
          lintegral_congr fun y => by
            rw [← ENNReal.rpow_natCast]; congr 1; push_cast; rfl
        rw [e]
        refine (ENNReal.rpow_le_rpow m (by positivity)).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2
        field_simp

/-- From a comparison of averages to approximate privacy. -/
theorem split_le {p q c a : ℝ} (hpq : p.HolderConjugate q) (x : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp c) * x ^ (1 / q) ≤
      ENNReal.ofReal (Real.exp a) * x + ENNReal.ofReal (Real.exp (c * p - a * (p - 1))) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have e : ENNReal.ofReal (Real.exp c) = ENNReal.ofReal (Real.exp (c - a / q)) *
      ENNReal.ofReal (Real.exp a) ^ (1 / q) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  rw [e, mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), add_comm]
  refine (ENNReal.young_inequality _ _ hpq).trans (add_le_add ?_ ?_)
  · refine (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le))).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    have : p / q = p - 1 := hpq.div_conj_eq_sub_one
    rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc, this]
  · refine (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le))).trans_eq ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

end Lakatos
