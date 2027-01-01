import Lakatos.Mechanisms.AlphaSpending
import LakatosTest.Fresh

/- Spending an error budget. A record with a refused request, the bound for fresh
p-values, and the same data used twice, for which the bound fails. -/
namespace LakatosTest.AlphaSpending
open Lakatos Mechanisms.AlphaSpending MeasureTheory ProbabilityTheory
open scoped ENNReal

def frac (a b : ℕ) (h : a ≤ b := by decide) : Fraction :=
  ⟨a / b, div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

/-- The data of a round are its p-value. The budget is 1/20. -/
def direct : ResearchGame Unit ((Unit × Fraction) × Fraction) (ℚ × Bool) :=
  rule (1/20) (fun _ u => u) measurable_snd

/-- Request 1/40 with p-value 1/50, then 1/20 with p-value 0, then 1/40 with
p-value 1/30, then nothing with p-value 0. -/
def recorded : Fin 5 → ℚ × Bool := direct.along ((),
  ![(((), frac 1 40), frac 1 50), (((), frac 1 20), frac 0 1), (((), frac 1 40), frac 1 30),
    (((), frac 0 1), frac 0 1)])

/-- The first claim is certified. The second asks for more than is left, so it
is refused and costs nothing, although its p-value is 0. The third is tested and
fails, which uses up the budget. The last has no share and is not certified. -/
theorem replies :
    recorded = ![(1/20, false), (1/40, true), (1/40, false), (0, false), (0, false)] := by
  decide +kernel

-- The same check by running the rule instead of proving the equation.
#guard recorded = ![(1/20, false), (1/40, true), (1/40, false), (0, false), (0, false)]

/-- **Fresh p-values.** Every claim is wrong, and each round brings a new valid
p-value. Whatever is requested, and however many rounds are played, the chance of
ever certifying a claim is at most 1/20. -/
theorem fresh (ν : Measure Fraction) [IsProbabilityMeasure ν]
    (valid : ∀ t : Fraction, ν.real {u | u ≤ t} ≤ t.val)
    (A : Analyst (Unit × Fraction) (ℚ × Bool)) :
    Measure.infinitePi (fun _ : ℕ => ν) {w | ∃ n,
      ((game (1/20) (fun _ u => u) measurable_snd (fun n (w : ℕ → Fraction) => w n)
        measurable_pi_apply).signal A (n+1) w).2 = true} ≤ 1/20 := by
  have := certified_le (α := 1/20) (pvalue := fun (_ : Unit) (u : Fraction) => u)
    (hp := measurable_snd) Fresh.past Fresh.draw_measurable
    (P := Measure.infinitePi fun _ : ℕ => ν) .univ (fun _ _ n t => ?_) A
  · refine le_trans (measure_mono fun w => ?_) (this.trans_eq ?_)
    · rintro ⟨n, h⟩; exact ⟨n, h, trivial⟩
    · rw [show (((1/20 : ℚ)) : ℝ) = 1/20 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
  · have hS : MeasurableSet {u : Fraction | u ≤ t} := (Set.to_countable _).measurableSet
    filter_upwards [Fresh.condExp_draw ν (f := {u : Fraction | u ≤ t}.indicator fun _ => 1)
      (measurable_const.indicator hS) n] with w hw
    refine hw.trans_le ?_
    rw [integral_indicator_const _ hS]
    simpa using valid t

/- **The same data in every round.** One of four outcomes is drawn. Claim `some j`
says that the outcome is not special, and its p-value is 1/4 on outcome j. Claim
`none` is a correct one. It tells the two halves apart at a cost of 1/8. -/

instance : MeasurableSpace (Option (Fin 4)) := ⊤
instance : MeasurableSingletonClass (Option (Fin 4)) := ⟨fun _ => trivial⟩

def reused (h : Option (Fin 4)) (u : Fin 4) : Fraction :=
  match h with
  | none => if u.val < 2 then frac 1 8 else frac 1 1
  | some j => if u = j then frac 1 4 else frac 1 1

/-- Each wrong claim has a valid p-value when the outcomes are equally likely. -/
theorem alone (j : Fin 4) (t : Fraction) :
    ((Finset.univ.filter fun u => reused (some j) u ≤ t).card : ℚ) / 4 ≤ t.val := by
  by_cases h1 : t.val = 1
  · have : (Finset.univ.filter fun u => reused (some j) u ≤ t).card ≤ 4 := Finset.card_le_univ _
    rw [h1, div_le_one (by norm_num)]; exact_mod_cast this
  have lt : t.val < 1 := lt_of_le_of_ne t.2.2 h1
  by_cases h4 : 1/4 ≤ t.val
  · have : (Finset.univ.filter fun u => reused (some j) u ≤ t) ⊆ {j} := fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      have : (1:ℚ) ≤ t.val := by simpa [reused, hne, frac] using (Subtype.coe_le_coe.mpr hu)
      linarith
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    have : ((Finset.univ.filter fun u => reused (some j) u ≤ t).card : ℚ) ≤ 1 := by
      exact_mod_cast this
    linarith
  · have : (Finset.univ.filter fun u => reused (some j) u ≤ t) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun u _ hu => h4 ?_
      have hu : (reused (some j) u).val ≤ t.val := hu
      refine le_trans ?_ hu
      simp only [reused]; split <;> norm_num [frac]
    rw [this]; simpa using t.2.1

/-- Learn the half from the correct claim, then claim one outcome in it. -/
def narrow : Analyst (Option (Fin 4) × Fraction) (ℚ × Bool)
  | 0 => ⟨fun _ => (none, frac 1 8), measurable_const⟩
  | _+1 => ⟨fun y => (some (if (y 1).2 then 0 else 2), frac 1 4),
      (measurable_of_countable fun b : ℚ × Bool =>
        ((some (if b.2 then 0 else 2), frac 1 4) : Option (Fin 4) × Fraction)).comp
        (measurable_pi_apply 1)⟩

/-- With a budget of 3/8, a wrong claim is certified in two of the four equally
likely outcomes, which is chance 1/2. -/
theorem reuse_fails :
    (Finset.univ.filter fun u : Fin 4 =>
      ((game (3/8) reused (measurable_of_finite _) (fun _ u => u) fun _ => measurable_id).signal
        narrow 2 u).2 = true).card = 2 ∧ (3/8 : ℚ) < 2/4 := by
  decide +kernel

end LakatosTest.AlphaSpending
