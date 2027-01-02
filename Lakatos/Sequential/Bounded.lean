import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Lakatos.Sequential.Confidence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/- A rational, second-moment-sensitive confidence sequence for the running average of
conditional means. No independence, stationarity or constant mean is assumed.
The log lower bound t/(1+t) keeps the observable boundaries rational. -/
namespace Lakatos.Sequential.Bounded
open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Observable contribution to a lower bound. The gap from x is s*x²/(1+s*x). -/
def adjust {K : Type*} [Field K] (s x : K) : K := x / (1 + s*x)

private theorem denom {s x : ℝ} (hs : |s| < 1) (hx : |x| ≤ 1) : 0 < 1+s*x := by
  have : |s*x| < 1 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg s) hx).trans_lt hs
  linarith [(abs_lt.mp this).1]

private theorem bounded_exp {s x : ℝ} (hs : |s| < 1) (hx : |x| ≤ 1) :
    Real.exp (s * adjust s x) ≤ 1 + s*x := by
  have pos := denom hs hx
  rw [← Real.le_log_iff_exp_le pos]
  refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos pos)
  unfold adjust
  field_simp
  ring

/-- An exponential factor dominated by an affine bet times a predictable weight. -/
theorem step {H : MeasurableSpace Ω} (hH : H ≤ m) {x : Ω → ℝ} (hx : Measurable[m] x)
    (bound : ∀ w, |x w| ≤ 1) {s : ℝ} (hs : |s| < 1) :
    Safe P H fun w => ENNReal.ofReal
      (Real.exp (s * (adjust s (x w) - P[x | H] w))) := by
  intro B hB
  have ix : Integrable x P := .of_bound hx.aestronglyMeasurable 1
    (.of_forall fun w => by simpa [Real.norm_eq_abs] using bound w)
  let a := fun w => Real.exp (-(s * P[x | H] w))
  have ha : Measurable[H] a :=
    (measurable_const.mul (stronglyMeasurable_condExp.measurable)).neg.exp
  have ha' := (ha.mono hH le_rfl).aestronglyMeasurable (μ := P)
  have lower : (fun _ => (-1:ℝ)) ≤ᵐ[P] P[x | H] := by
    simpa only [condExp_const hH] using
      condExp_mono (m := H) (integrable_const (-1:ℝ)) ix
        (.of_forall fun w => (abs_le.mp (bound w)).1)
  have upper : P[x | H] ≤ᵐ[P] fun _ => (1:ℝ) := by
    simpa only [condExp_const hH] using
      condExp_mono (m := H) ix (integrable_const (1:ℝ))
        (.of_forall fun w => (abs_le.mp (bound w)).2)
  have ab : ∀ᵐ w ∂P, ‖a w‖ ≤ Real.exp 1 := by
    filter_upwards [lower, upper] with w l u
    have d := denom hs (abs_le.mpr ⟨l,u⟩ : |P[x | H] w| ≤ 1)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith)
  have ia : Integrable a P := Integrable.of_bound ha' _ ab
  have iax : Integrable (fun w => a w * x w) P := ix.bdd_mul ha' ab
  let z := fun w => a w + s * (a w * x w)
  have iz : Integrable z P := ia.add (iax.const_mul s)
  have eq (w) : z w = a w * (1 + s * x w) := by simp only [z]; ring
  have nonneg (w) : 0 ≤ z w := by
    rw [eq]; exact mul_nonneg (Real.exp_pos _).le (denom hs (bound w)).le
  have le : ∫ w in B, z w ∂P ≤ P.real B := by
    have ie : Integrable (fun w => a w * P[x | H] w) P := integrable_condExp.bdd_mul ha' ab
    have same : ∫ w in B, a w * x w ∂P = ∫ w in B, a w * P[x | H] w ∂P := by
      rw [← setIntegral_condExp hH iax hB]
      exact setIntegral_congr_ae (hH _ hB)
        ((condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable iax ix).mono
          fun w hw _ => hw)
    have cmp : ∫ w in B, a w + s * (a w * P[x | H] w) ∂P ≤ ∫ _ in B, (1:ℝ) ∂P := by
      refine integral_mono (ia.add (ie.const_mul s)).integrableOn (integrable_const _) ?_
      intro w
      change a w + s * (a w * P[x | H] w) ≤ 1
      calc _ = a w * (s * P[x | H] w + 1) := by ring
           _ ≤ a w * Real.exp (s * P[x | H] w) :=
              mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
           _ = 1 := by simp [a, ← Real.exp_add]
    unfold z
    rw [integral_add ia.integrableOn (iax.const_mul s).integrableOn, integral_const_mul, same]
    rw [integral_add ia.integrableOn (ie.const_mul s).integrableOn, integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_one] at cmp
    exact cmp
  refine le_trans (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (q := z w) ?_) ?_
  · rw [eq, mul_sub, sub_eq_neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (bounded_exp hs (bound w)) (Real.exp_pos _).le
  · rw [← ofReal_integral_eq_lintegral_ofReal iz.integrableOn (.of_forall nonneg),
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal le

/-- For positive s this is a lower endpoint. Negative s gives the upper one.
At time zero we use the empty average, zero. -/
def endpoint {K : Type*} [Field K] (s k : K) {n : ℕ} (h : Fin n → K) : K :=
  ((∑ i, adjust s (h i)) - k / s) / (n : K)

def band {K : Type*} [Field K] (s k : K) {n : ℕ} (h : Fin n → K) : K × K :=
  (endpoint s k h, endpoint (-s) k h)

variable (F : Filtration ℕ m) (x : ℕ → Ω → ℝ)

/-- The average conditional expectation of the first n observations. -/
noncomputable def target (P : Measure Ω) (F : Filtration ℕ m) (x : ℕ → Ω → ℝ)
    (n : ℕ) (w : Ω) : ℝ := (∑ i ∈ Finset.range n, P[x i | F i] w) / (n : ℝ)

variable (hx : ∀ i, Measurable[F (i+1)] (x i)) (bound : ∀ i w, |x i w| ≤ 1)
include hx bound

theorem one_side {s : ℝ} (hs : |s| < 1) (nz : s ≠ 0) (k : ℝ) :
    ConfidenceSequence P (target P F x)
      (fun n w => {z | s * (endpoint s k (fun i : Fin n => x i.val w) - z) ≤ 0})
      (ENNReal.ofReal (Real.exp (-k))) := by
  let g := fun i w => Real.exp (s * (adjust s (x i w) - P[x i | F i] w))
  refine ConfidenceSequence.of_factors F g _ (Real.exp_pos _).le ?_
    (fun _ _ => (Real.exp_pos _).le)
    (fun i => step (F.le i) ((hx i).mono (F.le _) le_rfl) (bound i) hs) ?_
  · intro i
    have hm : Measurable[F (i+1)] (P[x i | F i]) :=
      stronglyMeasurable_condExp.measurable.mono (F.mono i.le_succ) le_rfl
    have adj : Measurable[F (i+1)] (fun w => adjust s (x i w)) :=
      (hx i).div (measurable_const.add (measurable_const.mul (hx i)))
    exact (measurable_const.mul (adj.sub hm)).exp
  · intro n w miss
    simp only [Set.mem_setOf, endpoint, target, not_le] at miss
    rw [Fin.sum_univ_eq_sum_range (fun i => adjust s (x i w)), ← sub_div, ← mul_div_assoc] at miss
    rcases n.eq_zero_or_pos with hn | hn
    · simp [hn] at miss
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ pos, zero_mul] at miss
    simp only [g, ← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    have cancel : s * (k/s) = k := by field_simp
    linarith

/-- Two-sided empirical bound. The observations need only be in [-1,1]
and revealed by the next step. Each endpoint uses the same tail budget. -/
theorem covers {s : ℝ} (hs : 0 < s) (small : s < 1) (k : ℝ) :
    ConfidenceSequence P (target P F x)
      (fun n w => let b := band s k (fun i : Fin n => x i.val w)
                  Set.Icc b.1 b.2)
      (ENNReal.ofReal (Real.exp (-k)) + ENNReal.ofReal (Real.exp (-k))) := by
  have sm : |s| < 1 := by rwa [abs_of_pos hs]
  refine ((one_side (P := P) F x hx bound sm hs.ne' k).inter
    (one_side F x hx bound (s := -s) (by rwa [abs_neg]) (neg_ne_zero.mpr hs.ne') k)).enlarge ?_
  intro n w z hz
  simp only [Set.mem_inter_iff, Set.mem_setOf] at hz
  change _ ≤ z ∧ z ≤ _
  constructor
  · exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hz.1 hs)
  · have h := hz.2
    rw [neg_mul, neg_nonpos] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hs)

omit hx bound

/-- A countable grid of bets. Index j spends at most 2 exp(-k) / 2^j
across the two tails. -/
def rate (j : ℕ) : ℚ := (1/2 : ℚ) ^ (j+1)

theorem rate_mem (l : ℕ) : (0:ℝ) < rate l ∧ (rate l : ℝ) < 1 := by
  unfold rate
  push_cast
  exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

noncomputable def risk (k : ℕ) : ℝ≥0∞ := 4 * ENNReal.ofReal (Real.exp (-(k : ℝ)))

private theorem budget (k : ℕ) :
    ∑' j : ℕ, (ENNReal.ofReal (Real.exp (-(k + (j:ℝ)))) +
      ENNReal.ofReal (Real.exp (-(k + (j:ℝ))))) ≤ risk k := by
  let c := ENNReal.ofReal (Real.exp (-(k : ℝ)))
  have half : ENNReal.ofReal (Real.exp (-1)) ≤ 2⁻¹ := by
    have e : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    simpa [one_div] using e
  have each (j : ℕ) : ENNReal.ofReal (Real.exp (-(k + (j:ℝ)))) ≤ c * (2⁻¹ : ℝ≥0∞)^j := by
    rw [neg_add, show -(j:ℝ) = j * (-1:ℝ) by ring, Real.exp_add, Real.exp_nat_mul,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Real.exp_pos _).le]
    exact mul_le_mul_right (pow_le_pow_left' half j) _
  refine (ENNReal.tsum_le_tsum fun i => add_le_add (each i) (each i)).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  change c * 2 + c * 2 ≤ 4 * c
  exact le_of_eq (by ring)

theorem risk_five : risk 5 ≤ 3/100 := by
  have huge : 134 ≤ Real.exp (5:ℝ) := by
    rw [show (5:ℝ) = (5:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5)
  unfold risk
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  norm_num [Real.exp_neg]
  field_simp
  linarith

/-- At each time the selected tuning index may depend on the data. -/
theorem grid (k : ℕ) (j : ℕ → Ω → ℕ) (hx : ∀ i, Measurable[F (i+1)] (x i))
    (bound : ∀ i w, |x i w| ≤ 1) :
    ConfidenceSequence P (target P F x)
      (fun n w => let b := band (rate (j n w) : ℝ) (k + (j n w : ℝ))
                    (fun i : Fin n => x i.val w)
                  Set.Icc b.1 b.2) (risk k) := by
  let sets := fun (l n : ℕ) w =>
    let b := band (rate l : ℝ) (k + (l:ℝ)) (fun i : Fin n => x i.val w)
    Set.Icc b.1 b.2
  refine (ConfidenceSequence.simultaneous (P := P) (target := target P F x)
    sets _ (fun l => ?_) (budget k)).enlarge ?_
  · exact covers F x hx bound (rate_mem l).1 (rate_mem l).2 _
  · intro n w z hz
    exact Set.mem_iInter.mp hz (j n w)

end Lakatos.Sequential.Bounded
