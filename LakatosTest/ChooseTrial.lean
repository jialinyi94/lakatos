import Lakatos

/- A small game, run to check the definitions. The world holds the winners of
two trials. An action names a trial, and the next signal is its winner. No
probability or statistical claim is involved. -/
namespace LakatosTest.ChooseTrial
open Lakatos ResearchGame MeasureTheory

abbrev World := Bool × Bool

def winner (w : World) (trial : Bool) : Bool := if trial then w.2 else w.1

/-- The first signal is constant, so nothing is known at the start. -/
def game : ResearchGame World Bool Bool
  | 0 => ⟨fun _ => false, measurable_const⟩
  | n + 1 => ⟨fun p => winner p.1 (p.2 (Fin.last n)), measurable_of_finite _⟩

/-- Ask about the trial named by the latest signal. -/
def follow : Analyst Bool Bool :=
  fun n => ⟨fun y => y (Fin.last n), measurable_pi_apply _⟩

def second : Analyst Bool Bool := fun _ => ⟨fun _ => true, measurable_const⟩

/-- The same game gives different signals to different analysts. -/
theorem runs :
    (List.ofFn (view game follow 2 (true, false)),
      List.ofFn (view game second 2 (true, false))) =
    ([false, true, false], [false, false, false]) := by decide

/-- The next action follows the reply, so it differs between worlds. -/
theorem adapts : action game follow 1 (true, false) ≠ action game follow 1 (false, true) := by
  decide

/-- A game may show the world at once. -/
def leaky : ResearchGame World Bool World := fun _ => ⟨Prod.fst, measurable_fst⟩

/-- Causal order alone does not bound the information. Without the availability
hypothesis, the conclusion of `info_le` fails for the filtration that knows
nothing. -/
theorem leaky_info (A : Analyst Bool World) :
    ¬ info leaky A ≤ Filtration.const ℕ ⊥ bot_le := by
  intro h
  let S : Set World := {(true, true)}
  have known : MeasurableSet[info leaky A 0] S :=
    ⟨{y | y 0 = (true, true)}, measurable_pi_apply 0 (measurableSet_singleton _), rfl⟩
  rcases MeasurableSpace.measurableSet_bot_iff.mp (h 0 S known) with e | e
  · exact Set.singleton_ne_empty _ e
  · have : ((false, false) : World) ∈ S := e ▸ Set.mem_univ _
    simp [S] at this

end LakatosTest.ChooseTrial
