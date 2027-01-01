import Lakatos.Sequential.Evidence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/- Evidence against the claim that observations from 0 to 1 have mean at most
`c`, given the past. Evidence starts at one. Before each observation a share of
it is staked, and the observation multiplies the stake by `x / c`. All numbers
are rational, so a program computes exactly what the theorems describe. -/
namespace Lakatos

/-- A rational number from 0 to 1. -/
abbrev Fraction := {x : ℚ // 0 ≤ x ∧ x ≤ 1}

namespace Sequential
open MeasureTheory
open scoped ENNReal

/-- One round. The share `b` is staked and `x` is observed. -/
def growth (c : ℚ) (b x : Fraction) : ℚ := 1 - b.val + b.val * (x.val / c)

/-- The evidence after the given stakes and observations. -/
def wealth (c : ℚ) {n : ℕ} (h : Fin n → Fraction × Fraction) : ℚ :=
  ∏ i, growth c (h i).1 (h i).2

theorem growth_nonneg {c : ℚ} (hc : 0 < c) (b x : Fraction) : 0 ≤ growth c b x :=
  add_nonneg (sub_nonneg.mpr b.2.2) (mul_nonneg b.2.1 (div_nonneg x.2.1 hc.le))

theorem wealth_nonneg {c : ℚ} (hc : 0 < c) {n : ℕ} (h : Fin n → Fraction × Fraction) :
    0 ≤ wealth c h :=
  Finset.prod_nonneg fun _ _ => growth_nonneg hc _ _

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A fixed stake is safe if the conditional mean is at most `c`. -/
theorem growth_safe {H : MeasurableSpace Ω} (hH : H ≤ m) {c : ℚ} (hc : 0 < c) {x : Ω → Fraction}
    (hx : Measurable[m] x) (null : P[fun w => ((x w).val : ℝ) | H] ≤ᵐ[P] fun _ => (c : ℝ))
    (b : Fraction) : Safe P H fun w => ENNReal.ofReal (growth c b (x w)) := by
  intro B hB
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have int : Integrable (fun w => ((x w).val : ℝ)) P :=
    .of_bound ((measurable_of_countable fun y : Fraction =>
      (y.val : ℝ)).comp hx).aestronglyMeasurable 1 (.of_forall fun w => by
        rw [Real.norm_of_nonneg (by exact_mod_cast (x w).2.1)]; exact_mod_cast (x w).2.2)
  have mean : ∫ w in B, ((x w).val : ℝ) ∂P ≤ c * P.real B := by
    rw [← setIntegral_condExp hH int hB]
    refine (setIntegral_mono_ae integrable_condExp.integrableOn
      (integrable_const _).integrableOn null).trans_eq ?_
    simp [mul_comm]
  have e (w : Ω) : ((growth c b (x w) : ℚ) : ℝ) = (1 - b.val) + b.val / c * (x w).val := by
    simp only [growth]; push_cast; ring
  have b0 : (0:ℝ) ≤ b.val := by exact_mod_cast b.2.1
  rw [← ofReal_integral_eq_lintegral_ofReal, ← ofReal_measureReal]
  · refine ENNReal.ofReal_le_ofReal ?_
    simp only [e]
    rw [integral_add (integrable_const _).integrableOn (int.integrableOn.const_mul _),
      integral_const_mul]
    have := mul_le_mul_of_nonneg_left mean (div_nonneg b0 hc'.le)
    have cancel : (b.val:ℝ) / c * (c * P.real B) = b.val * P.real B := by field_simp
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    linarith
  · simp only [e]
    exact ((integrable_const _).add (int.const_mul _)).integrableOn
  · exact .of_forall fun w => Rat.cast_nonneg.mpr (growth_nonneg hc b (x w))

variable {F : Filtration ℕ m} {c : ℚ} {b x : ℕ → Ω → Fraction}

private theorem grows (hc : 0 < c) (hb : ∀ n, Measurable[F n] (b n))
    (hx : ∀ n, Measurable[F (n+1)] (x n))
    (null : ∀ n, P[fun w => ((x n w).val : ℝ) | F n] ≤ᵐ[P] fun _ => (c : ℝ)) :
    let M := fun n w => ENNReal.ofReal (wealth c fun i : Fin n => (b i.val w, x i.val w))
    (∀ n, Measurable[F n] (M n)) ∧ ∀ n B, MeasurableSet[F n] B →
      ∫⁻ w in B, M (n+1) w ∂P ≤ ∫⁻ w in B, M n w ∂P := by
  intro M
  have ad (n : ℕ) : Measurable[F n] (M n) := by
    letI : MeasurableSpace Ω := F n
    refine (measurable_of_countable fun h : Fin n → Fraction × Fraction =>
      ENNReal.ofReal (wealth c h)).comp (measurable_pi_lambda _ fun i => ?_)
    exact ((hb i).mono (F.mono i.isLt.le) le_rfl).prodMk ((hx i).mono (F.mono i.isLt) le_rfl)
  refine ⟨ad, fun n B hB => ?_⟩
  have next (w : Ω) : M (n+1) w = M n w * ENNReal.ofReal (growth c (b n w) (x n w)) := by
    simp only [M, wealth, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    push_cast
    exact ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => by exact_mod_cast growth_nonneg hc _ _)
  simp only [next]
  exact Safe.choose (F.le n) (g := fun u w => ENNReal.ofReal (growth c u (x n w)))
    (fun u => (measurable_of_countable fun y => ENNReal.ofReal (growth c u y)).comp
      ((hx n).mono (F.le _) le_rfl)) (N := .univ)
    (fun u _ => growth_safe (F.le n) hc ((hx n).mono (F.le _) le_rfl) (null n) u)
    (hb n) (ad n) (fun _ h => absurd trivial h) hB

/-- **Evidence has mean at most one at every time.** Each stake may depend on
everything known before its observation. -/
theorem wealth_mean_le (hc : 0 < c) (hb : ∀ n, Measurable[F n] (b n))
    (hx : ∀ n, Measurable[F (n+1)] (x n))
    (null : ∀ n, P[fun w => ((x n w).val : ℝ) | F n] ≤ᵐ[P] fun _ => (c : ℝ)) (n : ℕ) :
    ∫⁻ w, ENNReal.ofReal (wealth c fun i : Fin n => (b i.val w, x i.val w)) ∂P ≤ 1 := by
  induction n with
  | zero => simp [wealth]
  | succ n ih => simpa using ((grows hc hb hx null).2 n .univ .univ).trans (by simpa using ih)

/-- **Evidence may be looked at after every round.** The chance that it ever
reaches `1 / α` is at most `α`. -/
theorem wealth_crosses_le (hc : 0 < c) (hb : ∀ n, Measurable[F n] (b n))
    (hx : ∀ n, Measurable[F (n+1)] (x n))
    (null : ∀ n, P[fun w => ((x n w).val : ℝ) | F n] ≤ᵐ[P] fun _ => (c : ℝ)) (α : ℚ) :
    P {w | ∃ n, 1 ≤ α * wealth c fun i : Fin n => (b i.val w, x i.val w)} ≤
      ENNReal.ofReal α := by
  obtain ⟨ad, step⟩ := grows hc hb hx null
  have := ville (P := P) (F := F) (M := fun n w => ENNReal.ofReal α *
      ENNReal.ofReal (wealth c fun i : Fin n => (b i.val w, x i.val w)))
    (fun n => measurable_const.mul (ad n)) fun n B hB => by
      rw [lintegral_const_mul _ ((ad _).mono (F.le _) le_rfl),
        lintegral_const_mul _ ((ad _).mono (F.le _) le_rfl)]
      gcongr 1
      exact step n B hB
  refine (measure_mono ?_).trans (this.trans_eq (by simp [wealth]))
  rintro w ⟨n, h⟩
  refine ⟨n, ?_⟩
  have pos := wealth_nonneg hc fun i : Fin n => (b i.val w, x i.val w)
  rw [← ENNReal.ofReal_mul' (by exact_mod_cast pos), ENNReal.one_le_ofReal]
  exact_mod_cast h

end Sequential
end Lakatos
