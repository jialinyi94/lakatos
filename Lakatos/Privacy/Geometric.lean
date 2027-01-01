import Lakatos.Privacy.Noise
import Mathlib.Probability.Distributions.Geometric

/- Two-sided geometric noise on a grid. It is the difference of two independent counts,
so it can be drawn exactly with fair bytes. -/
namespace Lakatos
open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

/-- How often a process continues before it stops, if it continues with chance `q`
every time. -/
noncomputable abbrev count (q : I) : Measure ℕ := geometricMeasure (σ q)

variable {q : I}

theorem lintegral_count (hq : q ≠ 1) (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂count q = ∑' k, ENNReal.ofReal (q ^ k * (1 - q)) * f k := by
  rw [count, geometricMeasure_eq (by simpa using hq), lintegral_sum_measure]
  simp [lintegral_smul_measure]

/-- One more step costs the factor `1 / q`. -/
theorem count_shift (hq : q ≠ 1) (f : ℕ → ℝ≥0∞) :
    ENNReal.ofReal q * ∫⁻ k, f (k + 1) ∂count q ≤ ∫⁻ k, f k ∂count q := by
  rw [lintegral_count hq, lintegral_count hq, ← ENNReal.tsum_mul_left]
  refine le_trans (le_of_eq (tsum_congr fun k => ?_))
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
      fun k => ENNReal.ofReal (q ^ k * (1 - q)) * f k)
  rw [← mul_assoc, ← ENNReal.ofReal_mul q.2.1]
  congr 2; ring

/-- The count is `m` or more with chance at most `q ^ m`. -/
theorem count_tail (hq : q ≠ 1) (m : ℕ) : count q (Set.Ici m) ≤ ENNReal.ofReal q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e (k : ℕ) : (Set.Ici (m+1)).indicator (1 : ℕ → ℝ≥0∞) (k+1) =
      (Set.Ici m).indicator 1 k := by simp [Set.indicator]
    rw [← lintegral_indicator_one measurableSet_Ici, lintegral_count hq,
      tsum_eq_zero_add' ENNReal.summable]
    simp only [e]
    rw [show (Set.Ici (m+1)).indicator (1 : ℕ → ℝ≥0∞) 0 = 0 by simp, mul_zero, zero_add, pow_succ']
    refine le_trans (le_of_eq ?_) (mul_le_mul_right ih _)
    rw [← lintegral_indicator_one measurableSet_Ici, lintegral_count hq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul q.2.1]
    congr 2; ring

/-- The difference of two independent counts. -/
noncomputable def twoSided (q : I) : Measure ℤ :=
  ((count q).prod (count q)).map fun k => (k.1 : ℤ) - k.2

instance : IsProbabilityMeasure (twoSided q) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

/-- A shift by `c` costs at most the factor `1 / q ^ |c|`. -/
theorem twoSided_shift (hq : q ≠ 1) (c : ℤ) (f : ℤ → ℝ≥0∞) :
    ENNReal.ofReal q ^ c.natAbs * ∫⁻ z, f (z + c) ∂twoSided q ≤ ∫⁻ z, f z ∂twoSided q := by
  have one (f : ℤ → ℝ≥0∞) : ENNReal.ofReal q * ∫⁻ z, f (z + 1) ∂twoSided q ≤
      ∫⁻ z, f z ∂twoSided q := by
    simp only [twoSided, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    rw [lintegral_prod_symm _ (measurable_of_countable _).aemeasurable,
      lintegral_prod_symm _ (measurable_of_countable _).aemeasurable,
      ← lintegral_const_mul _ (measurable_of_countable _)]
    refine lintegral_mono fun y => le_trans (le_of_eq ?_) (count_shift hq _)
    congr 1
    exact lintegral_congr fun x => by congr 1; push_cast; ring
  have neg (f : ℤ → ℝ≥0∞) : ENNReal.ofReal q * ∫⁻ z, f (z - 1) ∂twoSided q ≤
      ∫⁻ z, f z ∂twoSided q := by
    simp only [twoSided, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    rw [lintegral_prod _ (measurable_of_countable _).aemeasurable,
      lintegral_prod _ (measurable_of_countable _).aemeasurable,
      ← lintegral_const_mul _ (measurable_of_countable _)]
    refine lintegral_mono fun y => le_trans (le_of_eq ?_) (count_shift hq _)
    congr 1
    exact lintegral_congr fun x => by congr 1; push_cast; ring
  have many (s : ℤ) (step : ∀ f : ℤ → ℝ≥0∞, ENNReal.ofReal q * ∫⁻ z, f (z + s) ∂twoSided q ≤
      ∫⁻ z, f z ∂twoSided q) (m : ℕ) (f : ℤ → ℝ≥0∞) :
      ENNReal.ofReal q ^ m * ∫⁻ z, f (z + m * s) ∂twoSided q ≤ ∫⁻ z, f z ∂twoSided q := by
    induction m generalizing f with
    | zero => simp
    | succ m ih =>
      refine le_trans ?_ (step f)
      rw [pow_succ', mul_assoc]
      refine mul_le_mul_right (le_trans (le_of_eq ?_) (ih fun z => f (z + s))) _
      congr 1
      exact lintegral_congr fun z => by congr 1; push_cast; ring
  rcases Int.natAbs_eq c with e | e
  · have := many 1 one c.natAbs f
    rwa [mul_one, ← e] at this
  · have := many (-1) (by simpa [sub_eq_add_neg] using neg) c.natAbs f
    rwa [mul_neg_one, ← e] at this

/-- The difference has size `m` or more with chance at most `2 q ^ m`. -/
theorem twoSided_tail (hq : q ≠ 1) (m : ℕ) :
    twoSided q {z | m ≤ z.natAbs} ≤ 2 * ENNReal.ofReal q ^ m := by
  rw [twoSided, Measure.map_apply (measurable_of_countable _) (.of_discrete)]
  refine (measure_mono (t := Prod.fst ⁻¹' Set.Ici m ∪ Prod.snd ⁻¹' Set.Ici m) fun k hk => ?_).trans
    ((measure_union_le _ _).trans ?_)
  · simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici] at hk ⊢
    omega
  · rw [measurePreserving_fst.measure_preimage measurableSet_Ici.nullMeasurableSet,
      measurePreserving_snd.measure_preimage measurableSet_Ici.nullMeasurableSet, two_mul]
    exact add_le_add (count_tail hq m) (count_tail hq m)

/-- The chance to continue that gives scale `b` on a grid with step `h`. -/
noncomputable def continues (h b : ℝ) : I :=
  ⟨Real.exp (-|h / b|), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩

/-- Noise with scale `b` on the multiples of `h`. -/
noncomputable def gridNoise (h b : ℝ) : Measure ℝ :=
  (twoSided (continues h b)).map fun z : ℤ => h * (z : ℝ)

variable {h : ℝ}

private theorem continues_ne (hh : 0 < h) {b : ℝ} (hb : 0 < b) : continues h b ≠ 1 := by
  have : 0 < |h / b| := abs_pos.mpr (by positivity)
  exact fun e => (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr this)).ne (congrArg Subtype.val e)

private theorem continues_pow (hh : 0 < h) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ENNReal.ofReal (continues h b) ^ m = ENNReal.ofReal (Real.exp (-(h * m) / b)) := by
  rw [← ENNReal.ofReal_pow (continues h b).2.1]
  change ENNReal.ofReal (Real.exp _ ^ m) = _
  rw [← Real.exp_nat_mul, abs_of_pos (by positivity)]
  congr 2; ring

theorem gridNoise_shifts (hh : 0 < h) : Shifts (AddSubgroup.zmultiples h) (gridNoise h) where
  prob _ := Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  cost {b} hb c hc f hf := by
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hc
    have main := twoSided_shift (continues_ne hh hb) z fun y : ℤ => f (h * (y : ℝ))
    rw [continues_pow hh hb] at main
    rw [gridNoise, lintegral_map (by fun_prop) (measurable_of_countable _),
      lintegral_map hf (measurable_of_countable _)]
    have e : |z • h| / b = h * z.natAbs / b := by
      rw [zsmul_eq_mul, abs_mul, abs_of_pos hh, Nat.cast_natAbs, Int.cast_abs, mul_comm]
    have cancel : ENNReal.ofReal (Real.exp (h * z.natAbs / b)) *
        ENNReal.ofReal (Real.exp (-(h * z.natAbs) / b)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp [neg_div]
    rw [e]
    calc _ = ENNReal.ofReal (Real.exp (h * z.natAbs / b)) *
          (ENNReal.ofReal (Real.exp (-(h * z.natAbs) / b)) *
            ∫⁻ y : ℤ, f (h * ((y + z : ℤ) : ℝ)) ∂twoSided (continues h b)) := by
          rw [← mul_assoc, cancel, one_mul]
          exact lintegral_congr fun y => by congr 1; push_cast [zsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_right main _

/-- The noise has size `t` or more with chance at most `2 exp (-t / b)`. -/
theorem gridNoise_tails (hh : 0 < h) : Tails 2 (gridNoise h) := by
  intro b hb t _
  rw [gridNoise, Measure.map_apply (measurable_of_countable _)
    (measurableSet_le measurable_const (by fun_prop))]
  refine (measure_mono fun z hz => ?_).trans
    ((twoSided_tail (continues_ne hh hb) ⌈t / h⌉₊).trans ?_)
  · have hz : t ≤ |h * (z : ℝ)| := hz
    rw [abs_mul, abs_of_pos hh] at hz
    refine Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr ?_)
    rwa [Nat.cast_natAbs, Int.cast_abs, mul_comm]
  · rw [continues_pow hh hb, ENNReal.coe_ofNat]
    have := (div_le_iff₀ hh).mp (Nat.le_ceil (t / h))
    gcongr
    linarith

end Lakatos
