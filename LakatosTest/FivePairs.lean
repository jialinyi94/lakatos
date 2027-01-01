import Lakatos

/- Two instruments are compared in five trials without ties. Under the null the
trials are independent and fair. All 32 outcomes are then equally likely, so
probabilities are counts out of 32. The first action names a side, and support
is reported if that side won every trial. Any support is a false alarm. -/
namespace LakatosTest.FivePairs
open Lakatos ResearchGame

abbrev World := Fin 5 → Bool

/-- The analyst sees `y w` from the start and nothing else. -/
def reveal {Y : Type} [MeasurableSpace Y] (y : World → Y) : ResearchGame World Bool Y :=
  fun _ => ⟨fun p => y p.1, measurable_of_finite _⟩

def falseAlarms (side : World → Bool) : Nat :=
  (Finset.univ.filter fun w : World => ∀ i, w i = side w).card

/-- Which trials had the same winner as the first, but not who won. -/
def agreement (w : World) : World := fun i => w i == w 0

/-- However the analyst uses the agreement pattern, one outcome in 32 is a
false alarm. A clean sweep looks the same for both sides. -/
theorem agreement_one (A : Analyst Bool World) :
    falseAlarms (action (reveal agreement) A 0) = 1 := by
  let side := (A 0).val fun _ _ => true
  rw [falseAlarms, Finset.card_eq_one]
  refine ⟨fun _ => side, ?_⟩
  have sweep (c : Bool) : action (reveal agreement) A 0 (fun _ => c) = side :=
    congrArg (A 0).val (funext fun _ => funext fun _ => beq_self_eq_true c)
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    have same : w = fun _ => action (reveal agreement) A 0 w := funext h
    rw [same, sweep] at h
    exact funext fun i => (congrFun same i).trans (by rw [same, sweep])
  · rintro rfl _
    exact (sweep side).symm

/-- Discard everything seen. -/
def forget : Analyst Unit World := fun _ => ⟨fun _ => (), measurable_const⟩

/-- A side fixed without seeing anything: 1/32. This follows from the richer
game above, because showing nothing is a coarsening of the agreement pattern. -/
theorem fixed_one (A : Analyst Bool Unit) :
    falseAlarms (action (reveal fun _ => ()) A 0) = 1 :=
  transfer (reveal agreement) forget (fun act => falseAlarms (act 0) = 1) agreement_one A

/-- Name the side that won the first trial. -/
def follow : Analyst Bool World := fun _ => ⟨fun y => y 0 0, measurable_of_finite _⟩

/-- An analyst who sees the outcomes can reach 2/32. A guarantee need not carry
over from a game to one that reveals more. -/
theorem chosen_two : falseAlarms (action (reveal id) follow 0) = 2 := by decide

/-- Only the first is within a 5% limit. -/
theorem level : 20 * 1 ≤ Fintype.card World ∧ ¬ 20 * 2 ≤ Fintype.card World := by decide

end LakatosTest.FivePairs
