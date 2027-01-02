import Lakatos.Sequential.Confidence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/- Confidence sequences for the mean of unbounded observations. The conditional mean
is fixed and the conditional variance has a known upper bound `v`. The method is due to Catoni.
A large observation enters a score through a quadratic and not an exponential,
so the score has a finite mean whenever the variance is finite.

The set is given by its membership test. All formulas make sense over the
rational numbers, where a program can evaluate them, and over the reals, where
the theorems are stated. -/
namespace Lakatos.Sequential
open MeasureTheory
open scoped ENNReal

namespace Catoni

section Formula
variable {K : Type*} [Field K] [LinearOrder K]

/-- Catoni's influence function, after taking exponentials. -/
def influence (x : K) : K := if 0 ≤ x then 1 + x + x^2/2 else (1 - x + x^2/2)⁻¹

/-- One observation with error `y`, at tuning `l` and variance bound `v`. -/
def factor (v l y : K) : K := influence (l * y) / (1 + l^2 * v / 2)

/-- The evidence that the mean is above `c`. A record pairs the tuning chosen
before each observation with the observation. -/
def score (v c : K) {n : ℕ} (h : Fin n → K × K) : K := ∏ i, factor v (h i).1 ((h i).2 - c)

/-- The same record with every tuning negated. Its score is the evidence that the
mean is below `c`. -/
def flip {n : ℕ} (h : Fin n → K × K) : Fin n → K × K := fun i => (-(h i).1, (h i).2)

/-- The record shows that the mean is above `c`. Half of `α` is spent here. -/
def Above (α v c : K) {n : ℕ} (h : Fin n → K × K) : Prop := 1 ≤ α / 2 * score v c h

/-- The record shows that the mean is below `c`. The other half is spent here. -/
def Below (α v c : K) {n : ℕ} (h : Fin n → K × K) : Prop := Above α v c (flip h)

/-- The confidence set holds every candidate the record does not rule out. -/
def region (α v : K) {n : ℕ} (h : Fin n → K × K) : Set K := {c | ¬Above α v c h ∧ ¬Below α v c h}

instance (α v c : K) {n : ℕ} (h : Fin n → K × K) : Decidable (Above α v c h) :=
  inferInstanceAs (Decidable (_ ≤ _))

instance (α v c : K) {n : ℕ} (h : Fin n → K × K) : Decidable (Below α v c h) :=
  inferInstanceAs (Decidable (_ ≤ _))

instance (α v c : K) {n : ℕ} (h : Fin n → K × K) : Decidable (c ∈ region α v h) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable [IsStrictOrderedRing K]

private theorem quad_pos (x : K) : 0 < 1 + x + x^2/2 := by nlinarith [sq_nonneg (1 + x)]

private theorem quad_pos' (x : K) : 0 < 1 - x + x^2/2 := by nlinarith [sq_nonneg (1 - x)]

theorem influence_pos (x : K) : 0 < influence x := by
  unfold influence; split
  exacts [quad_pos x, inv_pos.mpr (quad_pos' x)]

/-- The one inequality behind the method. -/
theorem influence_le (x : K) : influence x ≤ 1 + x + x^2/2 := by
  unfold influence; split
  · exact le_rfl
  · rw [inv_le_iff_one_le_mul₀ (quad_pos' x)]
    nlinarith [sq_nonneg (x^2)]

theorem influence_mono : Monotone (influence : K → K) := by
  intro x y h
  unfold influence
  split <;> split
  · nlinarith
  · linarith
  · have a : (1 - x + x^2/2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    nlinarith [sq_nonneg y]
  · exact inv_anti₀ (quad_pos' y) (by nlinarith)

variable {α v c d : K} {n : ℕ} {h : Fin n → K × K}

theorem factor_pos (hv : 0 ≤ v) (l y : K) : 0 < factor v l y :=
  div_pos (influence_pos _) (by positivity)

theorem score_pos (hv : 0 ≤ v) (c : K) (h : Fin n → K × K) : 0 < score v c h :=
  Finset.prod_pos fun _ _ => factor_pos hv _ _

theorem Above.pos (hv : 0 ≤ v) (k : Above α v c h) : 0 < α := by
  by_contra q
  have := mul_nonpos_of_nonpos_of_nonneg (show α / 2 ≤ 0 by linarith) (score_pos hv c h).le
  exact absurd (k.trans this) (by norm_num)

/-- A mean shown to be above `c` is shown to be above every smaller number. -/
theorem Above.anti (hv : 0 ≤ v) (hl : ∀ i, 0 ≤ (h i).1) (k : Above α v c h) (le : d ≤ c) :
    Above α v d h := by
  refine k.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [k.pos hv]))
  refine Finset.prod_le_prod (fun i _ => (factor_pos hv _ _).le) fun i _ => ?_
  exact div_le_div_of_nonneg_right
    (influence_mono (mul_le_mul_of_nonneg_left (by linarith) (hl i))) (by positivity)

/-- A mean shown to be below `c` is shown to be below every larger number. -/
theorem Below.mono (hv : 0 ≤ v) (hl : ∀ i, 0 ≤ (h i).1) (k : Below α v c h) (le : c ≤ d) :
    Below α v d h := by
  refine k.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [Above.pos hv k]))
  refine Finset.prod_le_prod (fun i _ => (factor_pos hv _ _).le) fun i _ => ?_
  refine div_le_div_of_nonneg_right (influence_mono ?_) (by positivity)
  exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (hl i))

/-- With nonnegative tuning the confidence set has no gaps. Testing candidates
therefore gives an interval around it. -/
theorem region_ordConnected (hv : 0 ≤ v) (hl : ∀ i, 0 ≤ (h i).1) :
    (region α v h).OrdConnected :=
  ⟨fun _ a _ b _ e => ⟨fun k => a.1 (k.anti hv hl e.1), fun k => b.2 (k.mono hv hl e.2)⟩⟩

end Formula

/-! ### Rational arithmetic agrees with the real formulas -/

theorem influence_cast (x : ℚ) : ((influence x : ℚ) : ℝ) = influence (x : ℝ) := by
  unfold influence
  by_cases h : 0 ≤ x
  · rw [if_pos h, if_pos (by exact_mod_cast h)]; push_cast; rfl
  · rw [if_neg h, if_neg (by exact_mod_cast h)]; push_cast; rfl

theorem score_cast (v c : ℚ) {n : ℕ} (h : Fin n → ℚ × ℚ) :
    ((score v c h : ℚ) : ℝ) = score (v : ℝ) c fun i => (((h i).1 : ℝ), ((h i).2 : ℝ)) := by
  simp only [score, factor]
  push_cast [influence_cast]
  rfl

/-- **The program decides the real statement.** -/
theorem above_cast {α v c : ℚ} {n : ℕ} {h : Fin n → ℚ × ℚ} :
    Above (α : ℝ) v c (fun i => (((h i).1 : ℝ), ((h i).2 : ℝ))) ↔ Above α v c h := by
  unfold Above
  rw [← score_cast]
  exact_mod_cast Iff.rfl

theorem below_cast {α v c : ℚ} {n : ℕ} {h : Fin n → ℚ × ℚ} :
    Below (α : ℝ) v c (fun i => (((h i).1 : ℝ), ((h i).2 : ℝ))) ↔ Below α v c h := by
  rw [Below, Below, ← above_cast]
  unfold flip
  simp only [Rat.cast_neg]

end Catoni

/-! ### Coverage -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Given the information in `H`, the observation `x` has mean `μ` and variance at
most `v`. The statement uses integrals over events known in `H`. -/
structure Moments (P : Measure Ω) (H : MeasurableSpace Ω) (x : Ω → ℝ) (μ v : ℝ) : Prop where
  square : MemLp x 2 P
  mean : ∀ B, MeasurableSet[H] B → ∫ w in B, x w ∂P = μ * P.real B
  variance : ∀ B, MeasurableSet[H] B → ∫ w in B, (x w - μ)^2 ∂P ≤ v * P.real B

namespace Moments
variable [IsProbabilityMeasure P] {H : MeasurableSpace Ω} {x : Ω → ℝ} {μ v : ℝ}

/-- The same condition in terms of conditional expectations. -/
theorem of_condExp (hH : H ≤ m) (sq : MemLp x 2 P) (mean : P[x | H] =ᵐ[P] fun _ => μ)
    (var : P[fun w => (x w - μ)^2 | H] ≤ᵐ[P] fun _ => v) : Moments P H x μ v := by
  refine ⟨sq, fun B hB => ?_, fun B hB => ?_⟩
  · rw [← setIntegral_condExp hH (sq.integrable one_le_two) hB,
      integral_congr_ae (ae_restrict_of_ae mean)]
    simp [mul_comm]
  · have i : Integrable (fun w => (x w - μ)^2) P := (sq.sub (memLp_const μ)).integrable_sq
    rw [← setIntegral_condExp hH i hB]
    refine (setIntegral_mono_ae integrable_condExp.integrableOn
      (integrable_const _).integrableOn var).trans_eq ?_
    simp [mul_comm]

theorem nonneg (M : Moments P H x μ v) : 0 ≤ v := by
  have := (integral_nonneg fun w => sq_nonneg (x w - μ)).trans (M.variance .univ .univ)
  simpa using this

/-- The factor at the true mean is safe, for every fixed tuning of either sign. -/
theorem safe (M : Moments P H x μ v) (l : ℝ) :
    Safe P H fun w => ENNReal.ofReal (Catoni.factor v l (x w - μ)) := by
  intro B hB
  have z : 0 < 1 + l^2 * v / 2 := by have := M.nonneg; positivity
  have i1 : Integrable (fun w => x w - μ) P := (M.square.integrable one_le_two).sub
    (integrable_const μ)
  have i2 : Integrable (fun w => (x w - μ)^2) P := (M.square.sub (memLp_const μ)).integrable_sq
  let q := fun w => (1 + l * (x w - μ) + l^2 / 2 * (x w - μ)^2) / (1 + l^2 * v / 2)
  have le (w) : Catoni.factor v l (x w - μ) ≤ q w :=
    div_le_div_of_nonneg_right ((Catoni.influence_le _).trans_eq (by ring)) z.le
  have iq : Integrable q P := (((integrable_const 1).add (i1.const_mul l)).add
    (i2.const_mul (l^2 / 2))).div_const _
  refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (le w)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal iq.integrableOn
    (.of_forall fun w => (Catoni.factor_pos M.nonneg l _).le.trans (le w)), ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have zero : ∫ w in B, (x w - μ) ∂P = 0 := by
    rw [integral_sub (M.square.integrable one_le_two).integrableOn
      (integrable_const _).integrableOn, M.mean B hB]
    simp [mul_comm]
  have total : ∫ w in B, q w ∂P =
      (P.real B + l^2 / 2 * ∫ w in B, (x w - μ)^2 ∂P) / (1 + l^2 * v / 2) := by
    simp only [q]
    have i3 : Integrable (fun w => 1 + l * (x w - μ)) P := (integrable_const 1).add (i1.const_mul l)
    rw [integral_div, integral_add i3.integrableOn (i2.const_mul _).integrableOn,
      integral_add (integrable_const _).integrableOn (i1.const_mul l).integrableOn,
      integral_const_mul, integral_const_mul, zero]
    simp
  rw [total, div_le_iff₀ z]
  have := mul_le_mul_of_nonneg_left (M.variance B hB) (show 0 ≤ l^2 / 2 by positivity)
  linarith

end Moments

namespace Catoni
variable [IsProbabilityMeasure P] {F : Filtration ℕ m} {μ v : ℝ} {x l : ℕ → Ω → ℝ}

/-- The record after `n` observations. -/
def record {K : Type*} (l x : ℕ → Ω → K) (n : ℕ) (w : Ω) : Fin n → K × K :=
  fun i => (l i.val w, x i.val w)

theorem influence_measurable : Measurable (influence : ℝ → ℝ) := influence_mono.measurable

private theorem side (hx : ∀ n, Measurable[F (n+1)] (x n))
    (M : ∀ n, Moments P (F n) (x n) μ v) (hl : ∀ n, Measurable[F n] (l n))
    (few : ∀ n, (Set.range (l n)).Countable) (α : ℝ) :
    ConfidenceSequence P (fun _ _ => μ) (fun n w => {c | ¬Above α v c (record l x n w)})
      (ENNReal.ofReal (α / 2)) := by
  have meas (n : ℕ) (u : ℝ) : Measurable[F (n+1)] fun w => factor v u (x n w - μ) :=
    (influence_measurable.comp (((hx n).sub_const μ).const_mul u)).div_const _
  have both (n : ℕ) : Measurable[F (n+1)] fun w => factor v (l n w) (x n w - μ) := by
    have a : Measurable[F (n+1)] (l n) := (hl n).mono (F.mono n.le_succ) le_rfl
    exact (influence_measurable.comp (a.mul ((hx n).sub_const μ))).div
      (((a.pow_const 2).mul_const v).div_const 2 |>.const_add 1)
  have e : ENNReal.ofReal (α / 2) = ENNReal.ofReal (max (α / 2) 0) := by
    rcases le_total (α / 2) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  rw [e]
  refine .of_factors F (fun n w => factor v (l n w) (x n w - μ)) _ (le_max_right _ _) both
    (fun n w => (factor_pos (M n).nonneg _ _).le) (fun n B hB => ?_) fun n w h => ?_
  · -- The tuning takes countably many values, so it may be treated as fixed.
    have := (few n).to_subtype
    have k := Safe.choose (P := P) (F.le n) (N := .univ) (W := fun _ => 1)
      (g := fun (u : Set.range (l n)) w => ENNReal.ofReal (factor v u (x n w - μ)))
      (fun u => ((meas n u).mono (F.le _) le_rfl).ennreal_ofReal) (fun u _ => (M n).safe u)
      (c := fun w => ⟨l n w, w, rfl⟩) ((hl n).subtype_mk) measurable_const
      (fun _ h => absurd trivial h) hB
    simpa using k
  · have k : Above α v μ (record l x n w) := not_not.mp h
    refine le_trans k ?_
    rw [score, ← Fin.prod_univ_eq_prod_range (fun i => factor v (l i w) (x i w - μ))]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.prod_nonneg fun i _ => (factor_pos (M 0).nonneg _ _).le)

/-- **The mean stays in the set at all times at once**, except with chance at most
`α`. The observations may be unbounded and dependent. Each tuning may depend on
everything known before its observation. It must take countably many values,
which holds for any computed number and for any sequence fixed in advance. -/
theorem covers (hx : ∀ n, Measurable[F (n+1)] (x n)) (M : ∀ n, Moments P (F n) (x n) μ v)
    (hl : ∀ n, Measurable[F n] (l n)) (few : ∀ n, (Set.range (l n)).Countable) (α : ℝ) :
    ConfidenceSequence P (fun _ _ => μ) (fun n w => region α v (record l x n w))
      (ENNReal.ofReal α) := by
  have down := side hx M (l := fun n w => -l n w) (fun n => (hl n).neg) (fun n => by
    rw [show Set.range (fun w => -l n w) = (fun y => -y) '' Set.range (l n) from Set.range_comp ..]
    exact (few n).image _) α
  refine ((side hx M hl few α).inter down).trans_eq ?_
  rcases le_total 0 α with h | h
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_of_nonpos (by linarith), add_zero]

/-- **The same guarantee for exact rational arithmetic.** With chance at least
`1 - α`, no computed comparison with any rational number is ever wrong about the
real mean. This covers every candidate at every time, so the candidates may be
chosen after seeing all the data. -/
theorem never_wrong {x l : ℕ → Ω → ℚ} {v : ℚ} (hx : ∀ n, Measurable[F (n+1)] (x n))
    (M : ∀ n, Moments P (F n) (fun w => (x n w : ℝ)) μ v) (hl : ∀ n, Measurable[F n] (l n))
    (l_nn : ∀ n w, 0 ≤ l n w) (α : ℚ) :
    P {w | ∃ n, ∃ c : ℚ, (Above α v c (record l x n w) ∧ μ ≤ c) ∨
      (Below α v c (record l x n w) ∧ (c : ℝ) ≤ μ)} ≤ ENNReal.ofReal α := by
  refine (measure_mono ?_).trans (covers (l := fun n w => (l n w : ℝ))
    (fun n => measurable_from_top.comp (hx n)) M (fun n => measurable_from_top.comp (hl n))
    (fun n => (Set.countable_range ((↑) : ℚ → ℝ)).mono (by rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩)) α)
  have nn (n : ℕ) (w : Ω) : ∀ i, 0 ≤ (record (fun n w => (l n w : ℝ)) (fun n w => (x n w : ℝ))
      n w i).1 := fun i => Rat.cast_nonneg.mpr (l_nn i.val w)
  rintro w ⟨n, c, ⟨h, le⟩ | ⟨h, le⟩⟩
  · exact ⟨n, fun r => r.1 ((above_cast.mpr h).anti (M 0).nonneg (nn n w) le)⟩
  · exact ⟨n, fun r => r.2 ((below_cast.mpr h).mono (M 0).nonneg (nn n w) le)⟩

end Catoni
end Lakatos.Sequential
