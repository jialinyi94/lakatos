import Lakatos.Sequential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/- Countably many instruments each win or lose once per round. Rounds are
independent with a common law. Within a round the instruments may depend on each
other in any way. After every round the analyst sees all results so far, and may
claim that some instrument favours some side, skip, or pause the running tests. -/
namespace LakatosTest.Rows
open Lakatos ResearchGame Sequential MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Fresh data: a multiplier computed from an observation independent of the
information is safe as soon as its plain expectation is at most one. -/
theorem safe_of_indep {Ω 𝒳 : Type*} {m : MeasurableSpace Ω} [MeasurableSpace 𝒳] {P : Measure Ω}
    {H : MeasurableSpace Ω} (hH : H ≤ m) {X : Ω → 𝒳} (hX : Measurable[m] X)
    (ind : Indep H (MeasurableSpace.comap X inferInstance) P) {φ : 𝒳 → ℝ≥0∞} (hφ : Measurable φ)
    (mean : ∫⁻ w, φ (X w) ∂P ≤ 1) : Safe P H (fun w => φ (X w)) := by
  intro B hB
  calc _ = ∫⁻ w, B.indicator 1 w * φ (X w) ∂P := by
        rw [← lintegral_indicator (hH _ hB)]; congr 1; ext w; by_cases h : w ∈ B <;> simp [h]
    _ = (∫⁻ w, B.indicator 1 w ∂P) * ∫⁻ w, φ (X w) ∂P :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hH hX.comap_le ind
          (measurable_const.indicator hB) (hφ.comp (comap_measurable X))
    _ ≤ (∫⁻ w, B.indicator 1 w ∂P) * 1 := by gcongr
    _ = P B := by rw [mul_one, lintegral_indicator_one (hH _ hB)]

abbrev Row := ℕ → Bool
abbrev World := ℕ → Row

/-- An instrument and the side it is said to favour. -/
abbrev Claim := ℕ × Bool

/-- A new claim, if any, and whether running tests pause for this round. -/
abbrev Act := Option Claim × Bool

instance : MeasurableSpace (Option Claim) := ⊤
instance : MeasurableSingletonClass (Option Claim) := ⟨fun _ => trivial⟩

/-- Rows before round n. -/
def past : Filtration ℕ (inferInstance : MeasurableSpace World) where
  seq n := ⨆ r ∈ Set.Iio n, MeasurableSpace.comap (fun w : World => w r) inferInstance
  mono' _ _ h := biSup_mono fun _ hr => lt_of_lt_of_le hr h
  le' _ := iSup₂_le fun r _ => (measurable_pi_apply r).comap_le

/-- Signal n + 1 shows the whole of row n. -/
def rows : ResearchGame World Act Row
  | 0 => ⟨fun _ _ => false, measurable_const⟩
  | n+1 => ⟨fun p => p.1 n, (measurable_pi_apply n).comp measurable_fst⟩

/-- Evidence grows by half when the claimed side wins and halves when it loses. -/
noncomputable def bet (c : Claim) (x : Row) : ℝ≥0∞ := if x c.1 = c.2 then 3/2 else 1/2

/-- Only rows from the round of the claim on count, and not while paused. -/
noncomputable def mult (i k : ℕ) (u : Fin (k+1) → Act) (w : World) : ℝ≥0∞ :=
  if h : i ≤ k then
    match (u ⟨i, Nat.lt_succ_of_le h⟩).1 with
    | some c => if (u (Fin.last k)).2 then 1 else bet c (w k)
    | none => 1
  else 1

/-- The claimed side wins with probability at most one half. -/
def wrong (ν : Measure Row) : Set Act := {a | ∃ c, a.1 = some c ∧ ν {x | x c.1 = c.2} ≤ 1/2}

/-- Whatever the law of a row, and however the analyst reacts, the chance of any
false report is at most `α`, for every budget rule within `α`. -/
theorem rows_safe (ν : Measure Row) [IsProbabilityMeasure ν]
    (share : (i : ℕ) → (Fin (i+1) → Act) → ℝ≥0∞) {α : ℝ≥0∞}
    (budget : ∀ a : ℕ → Act, ∑' i, share i (fun j => a j.val) ≤ α) (A : Analyst Act Row) :
    Measure.infinitePi (fun _ : ℕ => ν) (falseReport rows A mult (wrong ν) share) ≤ α := by
  have hrow (k : ℕ) : Measurable[past (k+1)] (fun w : World => w k) :=
    Measurable.of_comap_le (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Iio (k+1)) =>
      MeasurableSpace.comap (fun w : World => w r) inferInstance) k (Nat.lt_succ_self k) le_rfl)
  have hset (c : Claim) : MeasurableSet {x : Row | x c.1 = c.2} :=
    (measurable_pi_apply (X := fun _ : ℕ => Bool) c.1) (measurableSet_singleton c.2)
  have hbet (c : Claim) : Measurable (bet c) := Measurable.ite (hset c) measurable_const measurable_const
  refine all_analysts rows past ?_ mult ?_ _ ?_ share budget A
  · intro k
    match k with
    | 0 => exact @measurable_const _ _ _ ((past 0).prod inferInstance) _
    | n+1 =>
      letI : MeasurableSpace World := past (n+1)
      exact (hrow n).comp measurable_fst
  · intro i k u
    unfold mult
    split
    · split
      · split
        · exact measurable_const
        · exact (hbet _).comp (hrow k)
      · exact measurable_const
    · exact measurable_const
  · rintro i k h u ⟨c, hc, hu⟩
    by_cases pause : (u (Fin.last k)).2
    · have : mult i k u = fun _ => 1 := by ext; simp [mult, h, hc, pause]
      intro B _
      simp [this]
    have : mult i k u = fun w => bet c (w k) := by ext; simp [mult, h, hc, pause]
    rw [this]
    refine safe_of_indep (past.le k) (measurable_pi_apply k) ?_ (hbet c) ?_
    · have := indep_iSup_of_disjoint (fun r => (measurable_pi_apply (X := fun _ : ℕ => Row) r).comap_le)
        ((iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x)
          fun _ => measurable_id)) (S := Set.Iio k) (T := {k}) (by simp)
      rw [iSup_singleton] at this; exact this
    · rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k).lintegral_comp (hbet c)]
      have e (x : Row) : bet c x = 1/2 + Set.indicator {x | x c.1 = c.2} 1 x := by
        by_cases won : x c.1 = c.2
        · simp only [bet, won, if_true, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
          rw [show (3:ℝ≥0∞) = 1 + 2 by norm_num, ENNReal.add_div,
            ENNReal.div_self (by norm_num) (by norm_num)]
        · simp [bet, won, Set.indicator]
      simp only [e]
      rw [lintegral_add_left measurable_const, lintegral_indicator_one (hset _)]
      simp only [lintegral_const, measure_univ, mul_one]
      calc _ ≤ (1/2 : ℝ≥0∞) + 1/2 := by gcongr
        _ = 1 := ENNReal.add_halves 1

/- ## A budget that depends on the actions so far -/

def claims (a : Act) : ℕ := if a.1.isSome then 1 else 0

/-- Each claim gets half of what is left. A round without a claim costs nothing. -/
noncomputable def halving (α : ℝ≥0∞) (i : ℕ) (u : Fin (i+1) → Act) : ℝ≥0∞ :=
  if (u (Fin.last i)).1.isSome then α / 2 ^ ∑ j, claims (u j) else 0

/-- No sequence of actions overspends, however many claims it makes. -/
theorem halving_budget (α : ℝ≥0∞) (a : ℕ → Act) :
    ∑' i, halving α i (fun j => a j.val) ≤ α := by
  let s n := ∑ j ∈ Finset.range n, claims (a j)
  have left (n : ℕ) :
      ∑ i ∈ Finset.range n, halving α i (fun j => a j.val) + α / 2 ^ s n = α := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have count : ∑ j : Fin (n+1), claims (a j.val) = s (n+1) :=
        Fin.sum_univ_eq_sum_range (fun j => claims (a j)) (n+1)
      rw [Finset.sum_range_succ, add_assoc]
      conv_rhs => rw [← ih]
      congr 1
      simp only [halving, count, Fin.val_last]
      have step : s (n+1) = s n + claims (a n) := Finset.sum_range_succ _ _
      by_cases h : (a n).1.isSome
      · have half : α / 2 ^ (s n + 1) = α / 2 ^ s n / 2 := by
          rw [pow_succ, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
          rfl
        rw [if_pos h, step, show claims (a n) = 1 from if_pos h, half]
        exact ENNReal.add_halves _
      · rw [if_neg h, step, show claims (a n) = 0 from if_neg h, zero_add, add_zero]
  exact ENNReal.tsum_le_of_sum_range_le fun n => le_self_add.trans (left n).le

theorem rows_halving (ν : Measure Row) [IsProbabilityMeasure ν] (α : ℝ≥0∞)
    (A : Analyst Act Row) :
    Measure.infinitePi (fun _ : ℕ => ν) (falseReport rows A mult (wrong ν) (halving α)) ≤ α :=
  rows_safe ν _ (halving_budget α) A

/-- Claim, skip, claim: the shares are one half, nothing and one quarter. -/
theorem halving_example (c : Claim) :
    let a : ℕ → Act := fun n => (if n = 1 then none else some c, false)
    (halving 1 0 fun j => a j.val) = 1/2 ∧ (halving 1 1 fun j => a j.val) = 0 ∧
      (halving 1 2 fun j => a j.val) = 1/4 := by
  refine ⟨by simp [halving, claims], by simp [halving], ?_⟩
  simp [halving, claims, Fin.sum_univ_succ]
  norm_num

end LakatosTest.Rows
