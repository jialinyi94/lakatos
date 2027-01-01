import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/- A discrete-time game between a research environment and one analyst who
remembers every visible signal. Signals and actions alternate, starting with
signal zero:

  signal n = G n (world, actions before n)
  action n = A n (signals up to and including n) -/
namespace Lakatos

/-- For every world and every sequence of past actions, the signal the analyst
sees next. The world includes all random inputs. Signal zero is what the
analyst knows at the start. -/
abbrev ResearchGame (Ω Q Y : Type*) [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Y] :=
  (n : ℕ) → {g : Ω × (Fin n → Q) → Y // Measurable g}

/-- For every sequence of signals seen so far, the next action. The analyst
never reads the world directly. -/
abbrev Analyst (Q Y : Type*) [MeasurableSpace Q] [MeasurableSpace Y] :=
  (n : ℕ) → {a : (Fin (n + 1) → Y) → Q // Measurable a}

namespace ResearchGame

variable {Ω Q Y : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Y]
variable (G : ResearchGame Ω Q Y) (A : Analyst Q Y)

/-- The analyst's own actions up to and including n can be reconstructed
from the signals alone. -/
def choices {n : ℕ} (y : Fin (n+1) → Y) : Fin (n+1) → Q :=
  fun i => (A i.val).val (y ∘ Fin.castLE i.isLt)

theorem choices_measurable (n : ℕ) : Measurable (choices A (n := n)) :=
  measurable_pi_lambda _ fun i =>
    (A i.val).property.comp (measurable_pi_lambda _ fun j =>
      measurable_pi_apply (Fin.castLE i.isLt j))

/-- Signals zero through n, built from the two equations. -/
def view : (n : ℕ) → Ω → Fin (n+1) → Y
  | 0, w => fun _ => (G 0).val (w, Fin.elim0)
  | n+1, w =>
    let y := view n w
    Fin.snoc (α := fun _ => Y) y ((G (n+1)).val (w, choices A y))

/-- The action chosen after seeing signals zero through n. -/
def action (n : ℕ) : Ω → Q := (A n).val ∘ view G A n

theorem view_prefix (n : ℕ) (w : Ω) :
    (view G A (n+1) w) ∘ Fin.castSucc = view G A n w := by
  rw [view]
  exact Fin.snoc_comp_castSucc

/-- The signal seen just before action n. -/
def signal (n : ℕ) (w : Ω) : Y := view G A n w (Fin.last n)

theorem view_restrict {i n : ℕ} (hin : i ≤ n) (w : Ω) :
    view G A n w ∘ Fin.castLE (Nat.succ_le_succ hin) = view G A i w := by
  induction hin with
  | refl => rfl
  | @step n _ ih =>
    rw [← ih, ← view_prefix G A n w]
    rfl

theorem view_eq_signal (n : ℕ) (w : Ω) (i : Fin (n+1)) :
    view G A n w i = signal G A i.val w :=
  congrFun (view_restrict G A (Nat.le_of_lt_succ i.isLt) w) (Fin.last i.val)

theorem choices_eq_action (n : ℕ) (w : Ω) (i : Fin (n+1)) :
    choices A (view G A n w) i = action G A i.val w :=
  congrArg (A i.val).val (view_restrict G A (Nat.le_of_lt_succ i.isLt) w)

/-- The generated signals and actions solve both equations. -/
theorem equations (w : Ω) (n : ℕ) :
    signal G A n w = (G n).val (w, fun i => action G A i.val w) ∧
    action G A n w = (A n).val (fun i => signal G A i.val w) := by
  constructor
  · cases n with
    | zero =>
      have he : (Fin.elim0 : Fin 0 → Q) = fun i => action G A i.val w :=
        funext fun i => Fin.elim0 i
      simp only [signal, view, he]
    | succ n =>
      simp only [signal, view, Fin.snoc_last, funext (choices_eq_action G A n w)]
  · exact congrArg (A n).val (funext (view_eq_signal G A n w))

/-- The equations determine the entire infinite interaction pointwise. -/
theorem unique (w : Ω) (x : ℕ → Q) (y : ℕ → Y)
    (hy : ∀ n, y n = (G n).val (w, fun i => x i.val))
    (hx : ∀ n, x n = (A n).val (fun i => y i.val)) :
    ∀ n, x n = action G A n w ∧ y n = signal G A n w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have same : y n = signal G A n w := by
      rw [hy, (equations G A w n).1,
          show (fun i : Fin n => x i.val) = (fun i => action G A i.val w) from
            funext fun i => (ih i.val i.isLt).1]
    refine ⟨?_, same⟩
    rw [hx, (equations G A w n).2]
    apply congrArg (A n).val
    funext i
    rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with he | hl
    · exact he.symm ▸ same
    · exact (ih i.val hl).2

end ResearchGame
end Lakatos
