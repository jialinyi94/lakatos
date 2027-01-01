import Lakatos.Information

/- Compare two feedback mechanisms on the same world. The coarser one shows
only what can be computed from the signals of the richer one so far. -/
namespace Lakatos.ResearchGame

variable {Ω Q Y Z : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace Z]
-- `K` turns the signals seen so far into a coarser signal. It has the same type
-- as an analyst whose actions are the coarser signals.
variable (G : ResearchGame Ω Q Y) (K : Analyst Z Y) (B : Analyst Q Z)

/-- Signals zero through n for a fixed world and sequence of past actions. -/
def along {n : ℕ} (u : Ω × (Fin n → Q)) (i : Fin (n+1)) : Y :=
  (G i.val).val (u.1, u.2 ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt))

theorem along_measurable (n : ℕ) : Measurable (along G (n := n)) :=
  measurable_pi_lambda _ fun i =>
    (G i.val).property.comp (measurable_fst.prodMk
      (measurable_pi_lambda _ fun j =>
        (measurable_pi_apply (Fin.castLE (Nat.le_of_lt_succ i.isLt) j)).comp measurable_snd))

/-- The game that shows `K` of the signals so far instead of the signals. -/
def coarsen : ResearchGame Ω Q Z :=
  fun n => ⟨(K n).val ∘ along G, (K n).property.comp (along_measurable G n)⟩

/-- Play the richer game as `B` would play the coarser one. -/
def simulate : Analyst Q Y :=
  fun n => ⟨(B n).val ∘ choices K, (B n).property.comp (choices_measurable K n)⟩

/-- The simulation takes the same actions in every world, and sees signals from
which those of the coarser game can be computed. -/
theorem coupling (w : Ω) (n : ℕ) :
    action G (simulate K B) n w = action (coarsen G K) B n w ∧
    (K n).val (view G (simulate K B) n w) = signal (coarsen G K) B n w := by
  let A := simulate K B
  refine unique (coarsen G K) B w (fun t => action G A t w)
    (fun t => (K t).val (view G A t w)) ?_ ?_ n
  · intro t
    apply congrArg (K t).val
    funext i
    rw [view_eq_signal, (equations G A w i.val).1]
    rfl
  · intro t
    apply congrArg (B t).val
    funext i
    exact congrArg (K i.val).val (view_restrict G A (Nat.le_of_lt_succ i.isLt) w)

/-- The analyst of the coarser game knows no more than the simulation. -/
theorem info_coarsen_le :
    info (coarsen G K) B ≤ info G (simulate K B) := by
  intro n
  refine MeasurableSpace.comap_le_comap_of_eq_comp (choices K)
    (choices_measurable K n) ?_
  funext w i
  rw [view_eq_signal, ← (coupling G K B w i.val).2]
  exact congrArg (K i.val).val (view_restrict G (simulate K B)
    (Nat.le_of_lt_succ i.isLt) w).symm

/-- A property of worlds and actions that holds for every analyst of a game
also holds for every analyst of a coarser one. The converse need not hold. The
same `goal` is used for both games. It may have fixed parameters, such as an
external filtration, but replacing the signals or `info` of one game by those of
the other requires a separate argument. -/
theorem transfer (goal : (ℕ → Ω → Q) → Prop)
    (h : ∀ A, goal (action G A)) : ∀ b, goal (action (coarsen G K) b) := by
  intro b
  have he : action G (simulate K b) = action (coarsen G K) b :=
    funext fun n => funext fun w => (coupling G K b w n).1
  rw [← he]
  exact h _

end Lakatos.ResearchGame
