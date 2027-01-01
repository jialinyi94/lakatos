import Lakatos.Sequential
import Mathlib.Probability.Distributions.Uniform

/- What goes wrong when one condition of `all_analysts` is dropped. In the first
two examples all claims are false, and some analyst makes a false report in
every world. The last two count equally likely outcomes. -/
namespace LakatosTest.Pitfalls
open Lakatos ResearchGame Sequential MeasureTheory
open scoped ENNReal

/-- The whole 5% budget goes to the claim made in round i. -/
noncomputable def only (i j : ℕ) : ℝ≥0∞ := if j = i then 1/20 else 0

theorem twenty {x : ℝ≥0∞} (h : 20 ≤ x) : 1 ≤ 1/20 * x := by
  calc (1 : ℝ≥0∞) = 1/20 * 20 := by
        rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    _ ≤ _ := by gcongr

/- **A signal that reveals the next result** (`available` fails). One value is
drawn from 32. An action claims that a given value is more likely than 1/32. The
draw multiplies its evidence by 32 if the value comes up, and by 0 if not. Later
rounds add nothing. -/

def draw {Y : Type} [MeasurableSpace Y] (y : Fin 32 → Y) : ResearchGame (Fin 32) (Fin 32) Y :=
  fun _ => ⟨fun p => y p.1, measurable_of_finite _⟩

noncomputable def hit (_ k : ℕ) (u : Fin (k+1) → Fin 32) (x : Fin 32) : ℝ≥0∞ :=
  if k = 0 ∧ x ≠ u 0 then 0 else if k = 0 then 32 else 1

/-- Claim the value that was shown. -/
def copy : Analyst (Fin 32) (Fin 32) := fun _ => ⟨fun y => y 0, measurable_pi_apply 0⟩

theorem leaked : falseReport (draw id) copy hit .univ (fun i _ => only 0 i) = .univ := by
  refine Set.eq_univ_of_forall fun x => ⟨0, 1, trivial, ?_⟩
  refine twenty (x := evidence (draw id) copy hit 0 1 x) ?_
  have : evidence (draw id) copy hit 0 1 x = 32 := by
    simp [evidence, hit, choices, copy, view, draw]
  rw [this]; norm_num

/-- All 32 values are equally likely. -/
noncomputable def uniform : Measure (Fin 32) := (PMF.uniformOfFintype (Fin 32)).toMeasure

instance : IsProbabilityMeasure uniform := by unfold uniform; infer_instance

theorem uniform_apply (c : Fin 32) : uniform {c} = 1/32 := by
  simp [uniform]

/-- Nothing is known at time zero, everything afterwards. -/
def unseen : Filtration ℕ (inferInstance : MeasurableSpace (Fin 32)) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' a b h := by
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha, show b ≠ 0 by omega]
  le' _ := le_top

/-- The same claims, test and budget are safe when nothing is shown. Only the
signal differs. -/
theorem not_leaked (A : Analyst (Fin 32) Unit) :
    uniform (falseReport (draw fun _ => ()) A hit .univ (fun i _ => only 0 i)) ≤ 1/20 := by
  refine all_analysts (draw fun _ => ()) unseen (fun _ => measurable_const) hit ?_ .univ ?_
    (fun i _ => only 0 i) (fun _ => ?_) A
  · intro i k u
    exact fun _ _ => trivial
  · intro i k h u _ B hB
    by_cases hk : k = 0
    · subst hk
      rcases MeasurableSpace.measurableSet_bot_iff.mp (show MeasurableSet[⊥] B from hB) with rfl | rfl
      · simp
      · have : hit i 0 u = Set.indicator {u 0} fun _ => 32 := by
          ext x; by_cases hx : x = u 0 <;> simp [hit, hx]
        rw [this, setLIntegral_univ, lintegral_indicator (measurableSet_singleton _)]
        simp only [lintegral_const, Measure.restrict_apply_univ, uniform_apply, measure_univ]
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    · simp [hit, hk]
  · rw [tsum_eq_single 0 fun i hi => by simp [only, hi]]
    simp [only]

/- **Results that are fair on average but not given the past** (`safe` fails).
One fair bit is drawn and every round repeats it. An action claims that a side
is favoured. Each round doubles the evidence or destroys it. -/

def echo : ResearchGame Bool Bool Bool
  | 0 => ⟨fun _ => false, measurable_const⟩
  | _ + 1 => ⟨fun p => p.1, measurable_fst⟩

def follow : Analyst Bool Bool := fun n => ⟨fun y => y (Fin.last n), measurable_pi_apply _⟩

noncomputable def double (side x : Bool) : ℝ≥0∞ := if x = side then 2 else 0

noncomputable def doubles (i k : ℕ) (u : Fin (k+1) → Bool) (x : Bool) : ℝ≥0∞ :=
  if h : i ≤ k then double (u ⟨i, Nat.lt_succ_of_le h⟩) x else 1

theorem echoed : falseReport echo follow doubles .univ (fun i _ => only 1 i) = .univ := by
  refine Set.eq_univ_of_forall fun x => ⟨1, 5, trivial, ?_⟩
  refine twenty (x := evidence echo follow doubles 1 5 x) ?_
  have side (k : ℕ) (h : 1 ≤ k) :
      choices follow (view echo follow k x) ⟨1, Nat.lt_succ_of_le h⟩ = x := by
    rw [choices_eq_action, (equations echo follow x 1).2]
    change signal echo follow 1 x = x
    rw [(equations echo follow x 1).1]; rfl
  have : evidence echo follow doubles 1 5 x = 2 ^ 5 := by
    simp [evidence, doubles, side, double]
  rw [this]; norm_num

/-- Each multiplier has mean one, but not given the bit that has been seen. -/
theorem echo_mean (P : Measure Bool) [IsProbabilityMeasure P] (fair : ∀ b, P {b} = 1/2)
    (side : Bool) : ∫⁻ x, double side x ∂P = 1 ∧ ¬ Safe P ⊤ (double side) := by
  have e : double side = Set.indicator {side} fun _ => 2 := by
    ext x; by_cases hx : x = side <;> simp [double, hx]
  have two : (2 : ℝ≥0∞) * (1/2) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  refine ⟨?_, fun h => ?_⟩
  · rw [e, lintegral_indicator (measurableSet_singleton _)]
    simp only [lintegral_const, Measure.restrict_apply_univ, fair, two]
  have := h {side} trivial
  rw [e, setLIntegral_indicator (measurableSet_singleton _)] at this
  simp only [Set.inter_self, lintegral_const, Measure.restrict_apply_univ, fair, two] at this
  exact absurd this (by norm_num)

/- **Counting a result seen before the claim** (`safe` fails, since the result is
already known). Six fair flips. The analyst sees
the first and claims that its side is favoured. All five flips that count must
agree. Counting only later flips gives 1/32. Counting the first one as well
gives 1/16, which exceeds 5%. -/

def flips : ResearchGame (Fin 6 → Bool) Bool Bool
  | 0 => ⟨fun _ => false, measurable_const⟩
  | n + 1 => ⟨fun p => p.1 (Fin.ofNat 6 n), measurable_of_finite _⟩

def claimed (w : Fin 6 → Bool) : Bool := action flips follow 1 w

theorem backdated :
    (Finset.univ.filter fun w : Fin 6 → Bool => ∀ i : Fin 5, w i.succ = claimed w).card = 2 ∧
    (Finset.univ.filter fun w : Fin 6 → Bool => ∀ i : Fin 5, w i.castSucc = claimed w).card = 4 ∧
    Fintype.card (Fin 6 → Bool) = 64 := by decide

/- **Spending the whole budget twice** (`budget` fails). Two independent claims
each need five wins in a row. Each alone has chance 1/32, within 5%. The chance
that either succeeds is 63/1024, which is not. -/

theorem overspent :
    (Finset.univ.filter fun w : Fin 32 × Fin 32 => w.1 = 0).card = 32 ∧
    (Finset.univ.filter fun w : Fin 32 × Fin 32 => w.1 = 0 ∨ w.2 = 0).card = 63 ∧
    Fintype.card (Fin 32 × Fin 32) = 1024 ∧ 20 * 32 ≤ 1024 ∧ ¬ 20 * 63 ≤ 1024 := by
  decide +kernel

end LakatosTest.Pitfalls
