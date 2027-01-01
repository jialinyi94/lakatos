import Lakatos.Mechanisms.Ladder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Uniform

/- The Ladder: single submissions, numbers for the sample size, and why a board must not
show the exact mean loss of every submission. -/
namespace LakatosTest.Ladder
open Lakatos Mechanisms Ladder MeasureTheory ProbabilityTheory ResearchGame

/-- A gain of one step or less changes nothing. -/
theorem small_gain : update (1/10) 5 (2/5) = 5 := by norm_num [update, Arithmetic.update]

/-- A larger gain changes the score to the nearest step. -/
theorem large_gain : update (1/10) 5 (9/25) = 4 := by
  have : round ((9:ℝ)/25/(1/10)) = 4 := by rw [round_eq, Int.floor_eq_iff]; norm_num
  rw [update, Arithmetic.update, if_pos (by norm_num), this]; rfl

/-- Rounding can give a score above 1. Here it is 2 steps of size 2/3. -/
theorem above_one : update (2/3) (top (2/3)) 1 = 2 := by
  have : round ((1:ℝ)/(2/3)) = 2 := by rw [round_eq, Int.floor_eq_iff]; norm_num
  rw [update, Arithmetic.update, if_pos (top_fires (by norm_num) le_rfl), this]; rfl

/-- With 4100 rows and steps of 1/10, 1000 adaptive submissions keep the score within
1/5 of the best population loss at all times, except with chance 1/20. -/
theorem thousand_submissions {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    {φ : Q × X → ℝ} (μ : Measure X) [IsProbabilityMeasure μ] (hφ : Measurable φ)
    (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (A : Analyst Q ℕ) :
    (Measure.pi fun _ : Fin 4100 => μ).real {s | ∃ t < 1000, 1/10 + 1/10 ≤
      |signal (game (1/10) hφ) A (t+1) s * (1/10) - best μ hφ A (1/10) t s|} ≤ 1/20 := by
  have e := Real.exp_one_gt_d9
  have h1 : Real.log 1000 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num), ← mul_one (7:ℝ), ← Nat.cast_ofNat (n := 7),
      Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show (2.7:ℝ) ≤ _ by linarith) 7)
  have h2 : Real.log (2 / (1/20)) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num), ← mul_one (4:ℝ), ← Nat.cast_ofNat (n := 4),
      Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show (2.7:ℝ) ≤ _ by linarith) 4)
  have hs : steps (1/10) = 10 := by norm_num [steps, Arithmetic.steps]
  refine rows μ (by norm_num) hφ φ_nn φ_le A (by norm_num) (by norm_num) (by norm_num) ?_
  rw [hs, div_le_iff₀ (by norm_num)]
  push_cast
  linarith

section Exact
variable {n : ℕ}

/-- A submission is a set of rows and a kind. -/
abbrev Entry (n : ℕ) := Bool × (Fin (2*n) → Bool)

/-- The first kind has loss 1 on the set and 1/2 elsewhere. The second kind has loss 0 on
the set and 1 elsewhere. -/
noncomputable def loss (p : Entry n × Fin (2*n)) : ℝ :=
  if p.1.1 then (if p.1.2 p.2 then 1 else 1/2) else (if p.1.2 p.2 then 0 else 1)

/-- The board shows the exact mean loss of the latest submission. -/
noncomputable def exact : ResearchGame (Fin n → Fin (2*n)) (Entry n) ℝ
  | 0 => ⟨fun _ => 0, measurable_const⟩
  | t+1 => ⟨fun a => mean loss a.1 (a.2 (Fin.last t)), measurable_of_countable _⟩

/-- First ask about every possible row. Then submit the set of rows that are in the table. -/
noncomputable def copier : Analyst (Entry n) ℝ := fun t =>
  if h : t < 2*n then ⟨fun _ => (true, fun x => decide (x = ⟨t, h⟩)), measurable_const⟩
  else ⟨fun y => (false, fun x => decide (1/2 < y ⟨x+1, by omega⟩)), by
    refine measurable_const.prodMk (measurable_pi_lambda _ fun x => ?_)
    exact measurable_to_bool (by
      simpa [Set.preimage] using measurableSet_lt measurable_const (measurable_pi_apply _))⟩

/-- **Exact scores fail.** After `2n+1` submissions the best mean loss on the table is 0,
for every table with `n` rows. The population loss of every submission is at least 1/2. -/
theorem exact_scores_fail (hn : 0 < n) (s : Fin n → Fin (2*n)) :
    haveI : NeZero (2*n) := ⟨by omega⟩
    mean loss s (action exact copier (2*n) s) = 0 ∧ ∀ i ≤ 2*n,
      1/2 ≤ population loss (PMF.uniformOfFintype (Fin (2*n))).toMeasure
        (action exact copier i s) := by
  haveI : NeZero (2*n) := ⟨by omega⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have early {t : ℕ} (h : t < 2*n) :
      action exact copier t s = (true, fun x => decide (x = ⟨t, h⟩)) := by
    simp [action, copier, h]
  have shown (x : Fin (2*n)) : 1/2 < signal exact copier (x+1) s ↔ ∃ i, s i = x := by
    have : signal exact copier (x+1) s = mean loss s (action exact copier x s) := by
      rw [(equations exact copier s (x+1)).1]; rfl
    rw [this, early x.isLt, mean, lt_div_iff₀ hn']
    have half : (1/2 : ℝ) * n = ∑ _i : Fin n, 1/2 := by simp; ring
    rw [half]
    constructor
    · intro h
      by_contra none
      push Not at none
      refine absurd h (not_lt.mpr (Finset.sum_le_sum fun i _ => ?_))
      simp [loss, none i]
    · rintro ⟨i, hi⟩
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · simp only [loss, if_true]; split_ifs <;> norm_num
      · simp [loss, hi]; norm_num
  have late : action exact copier (2*n) s = (false, fun x => decide (∃ i, s i = x)) := by
    rw [action, Function.comp_apply, copier, dif_neg (lt_irrefl _)]
    simp only [view_eq_signal, shown]
  have pop (q : Entry n) : population loss (PMF.uniformOfFintype (Fin (2*n))).toMeasure q =
      (∑ x, loss (q, x)) / (2*n) := by
    rw [population, PMF.integral_eq_sum]
    simp [PMF.uniformOfFintype_apply, ← Finset.mul_sum]
    ring
  refine ⟨?_, fun i hi => ?_⟩
  · rw [late, mean, div_eq_zero_iff]
    exact .inl (Finset.sum_eq_zero fun i _ => by simp [loss])
  rw [pop, le_div_iff₀ (by positivity)]
  rcases hi.lt_or_eq with h | rfl
  · rw [early h]
    have : (1/2 : ℝ) * (2*n) = ∑ _x : Fin (2*n), 1/2 := by simp; ring
    rw [this]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [loss, if_true]; split_ifs <;> norm_num
  · rw [late]
    have card : (Finset.univ.filter fun x => ∃ i, s i = x).card ≤ n := by
      have : (Finset.univ.filter fun x => ∃ i, s i = x) = Finset.univ.image s := by ext; simp
      rw [this]; simpa using Finset.card_image_le (s := Finset.univ) (f := s)
    have sum : ∑ x, loss ((false, fun x => decide (∃ i, s i = x)), x) =
        ∑ x : Fin (2*n), (1 - if ∃ i, s i = x then (1:ℝ) else 0) :=
      Finset.sum_congr rfl fun x _ => by by_cases h : ∃ i, s i = x <;> simp [loss, h]
    rw [sum, Finset.sum_sub_distrib, Finset.sum_boole]
    have : ((Finset.univ.filter fun x => ∃ i, s i = x).card : ℝ) ≤ n := by exact_mod_cast card
    have total : ∑ _x : Fin (2*n), (1:ℝ) = 2 * n := by simp
    rw [total]
    linarith

end Exact

/-- Exact rational steps. The first loss rounds up at half a step, a drop
equal to one grid step leaves the score in place and a larger drop succeeds. -/
def recorded : Fin 4 → ℕ :=
  (Ladder.rule (X := Unit) (loss := fun a : ℚ × Unit => a.1) (1/5)
    (measurable_of_countable _)).along
      ((fun _ : Fin 1 => ()), ![((1 / 2), ()), ((2 / 5), ()), ((1 / 5), ())])

theorem replies : recorded = ![7, 3, 3, 1] := by decide +kernel
#guard recorded = ![7, 3, 3, 1]
end LakatosTest.Ladder
