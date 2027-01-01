import Lakatos.Mechanisms.Holdout
import LakatosTest.Feedback

/- A holdout with 32 equally likely outcomes. Claim `(true, v)` passes only on
outcome `v`, so it passes with chance 1/32. All such claims are false. Claim
`(false, v)` asks for one of the two lowest binary digits of the outcome. -/
namespace LakatosTest.Holdout
open Lakatos Mechanisms.Holdout MeasureTheory ProbabilityTheory Feedback
open scoped ENNReal

abbrev Claim := Bool × World

def test (q : Claim) (u : World) : Bool :=
  if q.1 then u = q.2 else if q.2 = 0 then u.val % 2 = 1 else u.val / 2 % 2 = 1

def false_claims : Set Claim := {q | q.1 = true}

def holdout (m k : ℕ) : ResearchGame World Claim (Unit ⊕ Bool) :=
  game m k (explore := fun _ => ()) measurable_const (hold := id) measurable_id (test := test)
    (measurable_of_finite _)

/-- Claim outcome 0, then outcome 1, and so on. -/
def count : Analyst Claim (Unit ⊕ Bool) := fun n =>
  ⟨fun _ => (true, Fin.ofNat 32 n), measurable_const⟩

def heard : Unit ⊕ Bool → Bool := Sum.elim (fun _ => false) id

theorem heard_measurable : Measurable heard := measurable_const.sumElim measurable_id

/-- Ask for both digits, then claim the smallest outcome that fits the replies. -/
def narrow : Analyst Claim (Unit ⊕ Bool)
  | 0 => ⟨fun _ => (false, 0), measurable_const⟩
  | 1 => ⟨fun _ => (false, 1), measurable_const⟩
  | _+2 => ⟨fun y => (true, (if heard (y 1) then 1 else 0) + if heard (y 2) then 2 else 0),
      (measurable_of_finite fun b : Bool × Bool =>
        ((true, (if b.1 then 1 else 0) + if b.2 then 2 else 0) : Claim)).comp
        ((heard_measurable.comp (measurable_pi_apply 1)).prodMk
          (heard_measurable.comp (measurable_pi_apply 2)))⟩

/-- Claim the outcome seen in the exploration data. -/
def peek : Analyst Claim (World ⊕ Bool) := fun _ =>
  ⟨fun y => (true, Sum.elim id (fun _ => 0) (y 0)),
    measurable_const.prodMk ((measurable_id.sumElim measurable_const).comp (measurable_pi_apply 0))⟩

/-- **The exploration data must be independent of the holdout.** If they are the
same data, a single claim gives a false pass in every world. -/
theorem peeking (w : World) :
    (game 1 1 (explore := id) measurable_id (hold := id) measurable_id (test := test)
      (measurable_of_finite _)).signal peek 1 w = .inr true := by
  revert w; decide

/-- With two claims and a stop at the first pass, each claim has one record after
which it can pass, and there are two in total. -/
theorem counts : (∀ n < 2, ∑ j ∈ Finset.range 1, n.choose j = 1) ∧
    ∑ j ∈ Finset.range 1, (2).choose (j+1) = 2 := by decide

/-- The rule on recorded values. The exploration data are 5 and the holdout is
outcome 2. At most four claims are tested and one pass is allowed. -/
def recorded : Fin 4 → World ⊕ Bool :=
  (rule 4 1 (test := test) (measurable_of_finite _)).along
    ((5, 2), ![((true, 0), ()), ((false, 1), ()), ((true, 2), ())])

/-- The first claim fails and the second passes. The third would pass its test,
but the one pass is used up. -/
theorem replies : recorded = ![.inl 5, .inr false, .inr true, .inr false] := by decide

-- The same check by running the rule instead of proving the equation.
#guard recorded = ![.inl 5, .inr false, .inr true, .inr false]

variable {P : Measure World} [IsProbabilityMeasure P] (fair : ∀ w, P {w} = 1/32)
include fair

/-- **The bound for stopping at the first pass is reached.** -/
theorem first_exact :
    P {w | ∃ n, (holdout 2 1).signal count (n+1) w = .inr true ∧
      (holdout 2 1).action count n w ∈ false_claims} = 2 * (1/32) := by
  apply le_antisymm
  · have := first_le (m := 2) (hx := measurable_const) (hu := measurable_id)
      (ht := measurable_of_finite fun a : Claim × World => test a.1 a.2) (P := P)
      (explore := fun _ => ()) count (indepFun_const_left () id) (bad := false_claims)
      (Set.toFinite _).measurableSet (β := 1/32) fun q hq => by
        rw [show {w | test q (id w) = true} = {q.2} by
          ext; simp [test, show q.1 = true from hq], fair]
    simpa [holdout] using this
  · refine le_of_eq_of_le ?_
      (measure_mono (s := (({0, 1} : Finset World) : Set World)) fun w hw => ?_)
    · rw [← sum_measure_singleton, Finset.sum_pair (by decide), fair, fair, two_mul]
    · rcases (by simpa using hw : w = 0 ∨ w = 1) with rfl | rfl
      exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩]

omit [IsProbabilityMeasure P] in
/-- **Going on after a pass costs more.** Three claims, of which only the last is
false, can give a false pass with chance at least 4/32. This is more than three
times 1/32. -/
theorem later_costs :
    3 * (1/32) < P {w | ∃ n, (holdout 3 3).signal narrow (n+1) w = .inr true ∧
      (holdout 3 3).action narrow n w ∈ false_claims} := by
  refine lt_of_lt_of_le ?_ (measure_mono (s := ((Finset.univ.filter fun w : World => w.val < 4) :
    Finset World)) fun w hw => ⟨2, ?_, rfl⟩)
  · rw [← sum_measure_singleton]
    simp only [fair, Finset.sum_const, show (Finset.univ.filter fun w : World => w.val < 4).card = 4
      by decide, nsmul_eq_mul]
    exact ENNReal.mul_lt_mul_left (by simp) (by simp) (by norm_num)
  · have all : ∀ w : World, w.val < 4 → (holdout 3 3).signal narrow 3 w = .inr true := by decide
    exact all w (by simpa using hw)

end LakatosTest.Holdout
