import Lakatos.Inputs
import Lakatos.Sequential.ErrorControl
import Lakatos.Sequential.Wealth
import Mathlib.Probability.Notation

/- Spend a fixed error budget on a stream of claims. In each round the analyst
names a claim and requests part of the budget. If enough is left the request is
granted, and the claim is tested once on fresh data. -/
namespace Lakatos.Mechanisms.AlphaSpending
open MeasureTheory ProbabilityTheory ResearchGame Sequential
open scoped ENNReal

/-- A request is granted in full if enough is left. Otherwise nothing is granted. -/
def grant (left : ℚ) (request : Fraction) : ℚ := if request.val ≤ left then request.val else 0

/-- What is left of the budget `α` after the given requests. -/
def left (α : ℚ) : {n : ℕ} → (Fin n → Fraction) → ℚ
  | 0, _ => α
  | _+1, a =>
    let r := left α fun i => a i.castSucc
    r - grant r (a (Fin.last _))

/-- The share of the last of the given requests. -/
def share (α : ℚ) {n : ℕ} (a : Fin (n+1) → Fraction) : ℚ :=
  grant (left α fun i => a i.castSucc) (a (Fin.last n))

theorem share_nonneg (α : ℚ) {n : ℕ} (a : Fin (n+1) → Fraction) : 0 ≤ share α a := by
  unfold share grant; split
  exacts [(a _).2.1, le_rfl]

theorem share_le_one (α : ℚ) {n : ℕ} (a : Fin (n+1) → Fraction) : share α a ≤ 1 := by
  unfold share grant; split
  exacts [(a _).2.2, zero_le_one]

theorem left_succ (α : ℚ) {n : ℕ} (a : Fin (n+1) → Fraction) :
    left α a = left α (fun i => a i.castSucc) - share α a := rfl

/-- The budget is never overdrawn. -/
theorem left_ge (α : ℚ) {n : ℕ} (a : Fin n → Fraction) : min α 0 ≤ left α a := by
  induction n with
  | zero => exact min_le_left _ _
  | succ n ih =>
    have := ih fun i => a i.castSucc
    rw [left_succ, share, grant]
    split
    · exact (min_le_right _ _).trans (sub_nonneg.mpr ‹_›)
    · simpa using this

/-- **The shares add up to at most the budget**, for every sequence of requests. -/
theorem shares_le (α : ℚ) (a : ℕ → Fraction) :
    ∑' i, ENNReal.ofReal (share α fun j : Fin (i+1) => a j.val) ≤ ENNReal.ofReal α := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have spent : ∑ i ∈ Finset.range n, share α (fun j : Fin (i+1) => a j.val) =
      α - left α fun j : Fin n => a j.val := by
    induction n with
    | zero => simp [left]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, left_succ]
      simp only [Fin.val_castSucc]
      ring
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Rat.cast_nonneg.mpr (share_nonneg α _),
    ← Rat.cast_sum, spent, ENNReal.ofReal_le_ofReal_iff']
  have := left_ge α fun j : Fin n => a j.val
  rcases le_total α 0 with h | h
  · rw [min_eq_left h] at this
    exact .inr (by exact_mod_cast sub_nonpos.mpr this)
  · rw [min_eq_right h] at this
    exact .inl (by exact_mod_cast sub_le_self α this)

variable {H U : Type*} [MeasurableSpace H] [MeasurableSpace U]

/-- The action is a claim with the part of the budget requested for it. The
private input is fresh data, and `pvalue h u` tests claim `h` on it. A signal is
what is left of the budget, and whether the latest claim is certified. That
needs a positive share and a p-value no larger than the share. A refused request
leaves the budget unchanged and certifies nothing. -/
def rule (α : ℚ) (pvalue : H → U → Fraction) (hp : Measurable fun a : H × U => pvalue a.1 a.2) :
    ResearchGame Unit ((H × Fraction) × U) (ℚ × Bool)
  | 0 => ⟨fun _ => (α, false), measurable_const⟩
  | n+1 => ⟨fun a =>
      let requests := fun i => (a.2 i).1.2
      let last := a.2 (Fin.last n)
      (left α requests, decide (0 < share α requests ∧
        (pvalue last.1.1 last.2).val ≤ share α requests)),
      (measurable_of_countable fun b : (Fin (n+1) → Fraction) × Fraction =>
        (left α b.1, decide (0 < share α b.1 ∧ b.2.val ≤ share α b.1))).comp (by
          have h (i : Fin (n+1)) :
              Measurable fun a : Unit × (Fin (n+1) → (H × Fraction) × U) => a.2 i :=
            (measurable_pi_apply i).comp measurable_snd
          exact (measurable_pi_lambda _ fun i => (h i).fst.snd).prodMk
            (hp.comp ((h (Fin.last n)).fst.fst.prodMk (h (Fin.last n)).snd)))⟩

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The rule played with the data `x 0, x 1, ...`. -/
def game (α : ℚ) (pvalue : H → U → Fraction) (hp : Measurable fun a : H × U => pvalue a.1 a.2)
    (x : ℕ → Ω → U) (hx : ∀ n, Measurable (x n)) : ResearchGame Ω (H × Fraction) (ℚ × Bool) :=
  (rule α pvalue hp).withInputs (fun _ => ()) measurable_const x hx

variable {P : Measure Ω} [IsProbabilityMeasure P] {α : ℚ} {pvalue : H → U → Fraction}
  {hp : Measurable fun a : H × U => pvalue a.1 a.2} {x : ℕ → Ω → U}

theorem signal_succ (hx : ∀ n, Measurable (x n)) (A : Analyst (H × Fraction) (ℚ × Bool)) (n : ℕ)
    (w : Ω) :
    let G := game α pvalue hp x hx
    let requests := fun i : Fin (n+1) => (G.action A i.val w).2
    G.signal A (n+1) w = (left α requests, decide (0 < share α requests ∧
      (pvalue (G.action A n w).1 (x n w)).val ≤ share α requests)) :=
  (ResearchGame.equations _ A w (n+1)).1

/-- **A request beyond what is left is never certified**, whatever the data say. -/
theorem refused (hx : ∀ n, Measurable (x n)) (A : Analyst (H × Fraction) (ℚ × Bool)) (n : ℕ) (w : Ω)
    (over : ((game α pvalue hp x hx).signal A n w).1 <
      ((game α pvalue hp x hx).action A n w).2.val) :
    (game α pvalue hp x hx).signal A (n+1) w =
      (((game α pvalue hp x hx).signal A n w).1, false) := by
  have before : ((game α pvalue hp x hx).signal A n w).1 =
      left α fun i : Fin n => ((game α pvalue hp x hx).action A i.val w).2 := by
    cases n with
    | zero => rfl
    | succ n => rw [signal_succ]
  rw [before] at over ⊢
  have none : share α (fun i : Fin (n+1) => ((game α pvalue hp x hx).action A i.val w).2) = 0 :=
    if_neg (not_le.mpr over)
  rw [signal_succ]
  simp only [none, left_succ, sub_zero, lt_irrefl, false_and, decide_false]
  rfl

variable [Countable H] [MeasurableSingletonClass H] (F : Filtration ℕ m)
  (hx : ∀ n, Measurable[F (n+1)] (x n))

/-- **The chance of ever certifying a wrong claim is at most `α`.** For each wrong
claim, and given the past, the p-value computed from the data of a round must be
at most `t` with chance at most `t`. Claims and requests may depend on all
earlier signals, and there may be infinitely many. -/
theorem certified_le (wrong : Set H)
    (null : ∀ h ∈ wrong, ∀ n, ∀ t : Fraction,
      P⟦{w | pvalue h (x n w) ≤ t} | F n⟧ ≤ᵐ[P] fun _ => (t.val : ℝ))
    (A : Analyst (H × Fraction) (ℚ × Bool)) :
    let G := game α pvalue hp x fun n => (hx n).mono (F.le _) le_rfl
    P {w | ∃ n, (G.signal A (n+1) w).2 = true ∧ (G.action A n w).1 ∈ wrong} ≤
      ENNReal.ofReal α := by
  intro G
  let s {k : ℕ} (u : Fin (k+1) → H × Fraction) : ℚ := share α fun j => (u j).2
  let pass {k : ℕ} (u : Fin (k+1) → H × Fraction) : Set Ω :=
    {w | 0 < s u ∧ (pvalue (u (Fin.last k)).1 (x k w)).val ≤ s u}
  have hpass {k : ℕ} (u : Fin (k+1) → H × Fraction) : MeasurableSet[F (k+1)] (pass u) :=
    ((hp.comp measurable_prodMk_left).comp (hx k))
      (Set.to_countable {y : Fraction | 0 < s u ∧ y.val ≤ s u}).measurableSet
  let mult (i k : ℕ) (u : Fin (k+1) → H × Fraction) : Ω → ℝ≥0∞ :=
    if i = k then (pass u).indicator fun _ => (ENNReal.ofReal (s u))⁻¹ else 1
  refine (measure_mono ?_).trans (all_analysts G F
    (available_withInputs F _ _ _ measurable_const hx) mult ?_ {a | a.1 ∈ wrong} ?_
    (fun _ u => ENNReal.ofReal (s u)) (fun a => shares_le α fun i => (a i).2) A)
  · rintro w ⟨n, h, hw⟩
    refine ⟨n, 1, hw, ?_⟩
    rw [signal_succ] at h
    have e : choices A (view G A n w) = fun i => G.action A i.val w :=
      funext (choices_eq_action G A n w)
    have h' : w ∈ pass (fun i : Fin (n+1) => G.action A i.val w) := of_decide_eq_true h
    have pos : 0 < ENNReal.ofReal (s fun i : Fin (n+1) => G.action A i.val w) :=
      ENNReal.ofReal_pos.mpr (Rat.cast_pos.mpr h'.1)
    have ev : evidence G A mult n 1 w =
        (ENNReal.ofReal (s fun i : Fin (n+1) => G.action A i.val w))⁻¹ := by
      rw [evidence, Finset.prod_range_one]
      change mult n n (choices A (view G A n w)) w = _
      rw [e]
      simp only [mult, if_true]
      exact Set.indicator_of_mem h' _
    rw [e, ev]
    exact (ENNReal.mul_inv_cancel pos.ne' ENNReal.ofReal_ne_top).ge
  · intro i k u
    simp only [mult]
    split
    · exact measurable_const.indicator (hpass u)
    · exact measurable_const
  · intro i k h u hu B hB
    simp only [mult]
    split
    case isFalse => simp
    case isTrue eq =>
    subst eq
    have hm := (F.le _ _ (hpass u))
    rw [lintegral_indicator_const hm, Measure.restrict_apply hm]
    let t : Fraction := ⟨s u, share_nonneg α _, share_le_one α _⟩
    have hS : MeasurableSet[m] {w | pvalue (u (Fin.last i)).1 (x i w) ≤ t} :=
      F.le _ _ (((hp.comp measurable_prodMk_left).comp (hx i))
        (Set.to_countable {y : Fraction | y ≤ t}).measurableSet)
    have bound : P.real ({w | pvalue (u (Fin.last i)).1 (x i w) ≤ t} ∩ B) ≤ s u * P.real B := by
      have int : Integrable ({w | pvalue (u (Fin.last i)).1 (x i w) ≤ t}.indicator
          fun _ => (1:ℝ)) P := (integrable_const _).indicator hS
      have := setIntegral_condExp (F.le i) int hB
      rw [integral_indicator_const _ hS, measureReal_restrict_apply hS, smul_eq_mul,
        mul_one] at this
      rw [← this]
      refine (setIntegral_mono_ae integrable_condExp.integrableOn
        (integrable_const _).integrableOn (null _ hu i t)).trans_eq ?_
      simp [t, mul_comm]
    have le : P (pass u ∩ B) ≤ ENNReal.ofReal (s u) * P B := by
      refine (measure_mono (Set.inter_subset_inter_left B fun w hw => hw.2)).trans ?_
      rw [← ofReal_measureReal (s := B), ← ENNReal.ofReal_mul' measureReal_nonneg,
        ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal bound
    calc _ ≤ (ENNReal.ofReal (s u))⁻¹ * (ENNReal.ofReal (s u) * P B) := by gcongr
      _ ≤ 1 * P B := by rw [← mul_assoc]; gcongr; exact ENNReal.inv_mul_le_one _
      _ = P B := one_mul _

end Lakatos.Mechanisms.AlphaSpending
