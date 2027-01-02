import Lakatos.Sequential.Bounded

/- A confidence band centred at the sample mean. Its width depends on how well
each observation was predicted from the past, through the squared errors of the
predictions. Good predictions give a narrow band. Bad ones cost width and never
validity. The result follows from `Bounded`, applied to the prediction errors. -/
namespace Lakatos.Sequential.EmpiricalBernstein
open MeasureTheory
open scoped ENNReal

/-- Half the width of the band. A record pairs the prediction made before each
observation with the observation. -/
def radius {K : Type*} [Field K] (s k : K) {n : ℕ} (h : Fin n → K × K) : K :=
  (k / s + s / (1 - s) * ∑ i, ((h i).2 - (h i).1)^2) / (n : K)

/-- The sample mean plus and minus the radius. With no observations both ends are
zero, as is the target. -/
def band {K : Type*} [Field K] (s k : K) {n : ℕ} (h : Fin n → K × K) : K × K :=
  let c := (∑ i, (h i).2) / (n : K)
  (c - radius s k h, c + radius s k h)

/-- Rational arithmetic gives the band of the theorems. -/
theorem band_cast (s k : ℚ) {n : ℕ} (h : Fin n → ℚ × ℚ) :
    band (s : ℝ) k (fun i => (((h i).1 : ℝ), ((h i).2 : ℝ))) =
      (((band s k h).1 : ℝ), ((band s k h).2 : ℝ)) := by
  simp only [band, radius]
  push_cast
  rfl

private theorem error_le {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

/-- Each adjusted error is within `s / (1 - s)` squared errors of the error. -/
private theorem adjust_near {s y : ℝ} (hs : 0 < s) (small : s < 1) (hy : |y| ≤ 1) :
    y - s / (1 - s) * y^2 ≤ Bounded.adjust s y ∧
      Bounded.adjust (-s) y ≤ y + s / (1 - s) * y^2 := by
  obtain ⟨lo, hi⟩ := abs_le.mp hy
  have z : 0 < 1 - s := by linarith
  have a : 1 - s ≤ 1 + s * y := by nlinarith
  have b : 1 - s ≤ 1 + -s * y := by nlinarith
  have gap (u : ℝ) (hu : 1 - s ≤ u) : s * y^2 / u ≤ s / (1 - s) * y^2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) z hu
  have e1 : Bounded.adjust s y = y - s * y^2 / (1 + s * y) := by
    rw [Bounded.adjust, eq_sub_iff_add_eq, ← add_div, div_eq_iff (z.trans_le a).ne']; ring
  have e2 : Bounded.adjust (-s) y = y + s * y^2 / (1 + -s * y) := by
    rw [Bounded.adjust, ← sub_eq_iff_eq_add, ← sub_div, div_eq_iff (z.trans_le b).ne']; ring
  rw [e1, e2]
  exact ⟨by linarith [gap _ a], by linarith [gap _ b]⟩

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (F : Filtration ℕ m) (x r : ℕ → Ω → ℝ)

/-- Shift a band for the errors back to the observations. The tuning may depend
on the time and on the data, so this serves one tuning and the whole grid. -/
private theorem shift (hx : ∀ i, Measurable[F (i+1)] (x i)) (hr : ∀ i, Measurable[F i] (r i))
    (x01 : ∀ i w, x i w ∈ Set.Icc 0 1) (r01 : ∀ i w, r i w ∈ Set.Icc 0 1)
    {s k : ℕ → Ω → ℝ} (hs : ∀ n w, 0 < s n w) (small : ∀ n w, s n w < 1) {α : ℝ≥0∞}
    (valid : ConfidenceSequence P (Bounded.target P F fun i w => x i w - r i w)
      (fun n w => let b := Bounded.band (s n w) (k n w) (fun i : Fin n => x i.val w - r i.val w)
                  Set.Icc b.1 b.2) α) :
    ConfidenceSequence P (Bounded.target P F x)
      (fun n w => let b := band (s n w) (k n w) (fun i : Fin n => (r i.val w, x i.val w))
                  Set.Icc b.1 b.2) α := by
  have int {f : Ω → ℝ} (hf : Measurable[m] f) (f01 : ∀ w, f w ∈ Set.Icc 0 1) : Integrable f P :=
    .of_bound hf.aestronglyMeasurable 1 (.of_forall fun w => by
      rw [Real.norm_of_nonneg (f01 w).1]; exact (f01 w).2)
  -- A prediction is known, so it is its own conditional mean.
  have centre : ∀ᵐ w ∂P, ∀ i, P[fun w => x i w - r i w | F i] w = P[x i | F i] w - r i w := by
    refine ae_all_iff.mpr fun i => ?_
    have ir := int ((hr i).mono (F.le _) le_rfl) (r01 i)
    filter_upwards [condExp_sub (int ((hx i).mono (F.le _) le_rfl) (x01 i)) ir (F i)] with w hw
    refine hw.trans ?_
    rw [Pi.sub_apply, condExp_of_stronglyMeasurable (F.le i) (hr i).stronglyMeasurable ir]
  refine (measure_mono_ae ?_).trans valid
  filter_upwards [centre] with w hw
  rintro ⟨n, miss⟩
  refine ⟨n, fun hit => miss ?_⟩
  have near (i : ℕ) := adjust_near (hs n w) (small n w) (error_le (x01 i w) (r01 i w))
  have shifted : Bounded.target P F (fun i w => x i w - r i w) n w =
      Bounded.target P F x n w - (∑ i : Fin n, r i.val w) / n := by
    simp only [Bounded.target, hw, Finset.sum_sub_distrib, sub_div,
      Fin.sum_univ_eq_sum_range fun i => r i w]
  have low := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => (near i.val).1
  have high := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => (near i.val).2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at low high
  have n0 : (0:ℝ) ≤ n := n.cast_nonneg
  obtain ⟨h1, h2⟩ := hit
  rw [shifted] at h1 h2
  simp only [Bounded.band, Bounded.endpoint, div_neg, sub_neg_eq_add] at h1 h2
  have l := div_le_div_of_nonneg_right low n0
  have u := div_le_div_of_nonneg_right high n0
  simp only [sub_div, add_div] at h1 h2 l u
  constructor <;> simp only [band, radius, add_div] <;> linarith

/-- **The average conditional mean stays in the band at all times at once**,
except with chance at most `2 exp(-k)`. Observations and predictions are between
0 and 1. Each prediction uses only what is known before its observation. Nothing
is assumed about its quality, and the conditional means may change. -/
theorem covers (hx : ∀ i, Measurable[F (i+1)] (x i)) (hr : ∀ i, Measurable[F i] (r i))
    (x01 : ∀ i w, x i w ∈ Set.Icc 0 1) (r01 : ∀ i w, r i w ∈ Set.Icc 0 1)
    {s : ℝ} (hs : 0 < s) (small : s < 1) (k : ℝ) :
    ConfidenceSequence P (Bounded.target P F x)
      (fun n w => let b := band s k (fun i : Fin n => (r i.val w, x i.val w))
                  Set.Icc b.1 b.2)
      (ENNReal.ofReal (Real.exp (-k)) + ENNReal.ofReal (Real.exp (-k))) :=
  shift F x r hx hr x01 r01 (s := fun _ _ => s) (k := fun _ _ => k) (fun _ _ => hs)
    (fun _ _ => small) (Bounded.covers F _
      (fun i => (hx i).sub ((hr i).mono (F.mono i.le_succ) le_rfl))
      (fun i w => error_le (x01 i w) (r01 i w)) hs small k)

/-- **The tuning may be picked from a grid after seeing the data**, for example to
make the band narrowest. The budget is that of `Bounded.grid`. -/
theorem grid (hx : ∀ i, Measurable[F (i+1)] (x i)) (hr : ∀ i, Measurable[F i] (r i))
    (x01 : ∀ i w, x i w ∈ Set.Icc 0 1) (r01 : ∀ i w, r i w ∈ Set.Icc 0 1)
    (k : ℕ) (j : ℕ → Ω → ℕ) :
    ConfidenceSequence P (Bounded.target P F x)
      (fun n w => let b := band (Bounded.rate (j n w) : ℝ) (k + (j n w : ℝ))
                    (fun i : Fin n => (r i.val w, x i.val w))
                  Set.Icc b.1 b.2) (Bounded.risk k) := by
  exact shift F x r hx hr x01 r01 (s := fun n w => (Bounded.rate (j n w) : ℝ))
    (k := fun n w => k + (j n w : ℝ)) (fun _ _ => (Bounded.rate_mem _).1) (fun _ _ => (Bounded.rate_mem _).2)
    (Bounded.grid F _ k j (fun i => (hx i).sub ((hr i).mono (F.mono i.le_succ) le_rfl))
      (fun i w => error_le (x01 i w) (r01 i w)))

end Lakatos.Sequential.EmpiricalBernstein
