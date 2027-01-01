import Lakatos.Coarsen

/- Separate the rule that computes each signal from the world it is played in.
The world of a rule is the initial data, and each of its actions is a question
together with the private input used to answer it. A program can run the rule on
recorded values. A theorem can use the same rule with random data and inputs. -/
namespace Lakatos.ResearchGame

variable {Ω D Q I Y : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace Q]
  [MeasurableSpace I] [MeasurableSpace Y]

/-- Play the rule `R` with data `d w` and private inputs `x 0 w, x 1 w, ...`.
The analyst chooses only the questions. Input `i` belongs to question `i`, so it
is first used for signal `i+1`. -/
def withInputs (R : ResearchGame D (Q × I) Y) (d : Ω → D) (hd : Measurable d) (x : ℕ → Ω → I)
    (hx : ∀ n, Measurable (x n)) : ResearchGame Ω Q Y :=
  fun n => ⟨fun a => (R n).val (d a.1, fun i => (a.2 i, x i.val a.1)),
    (R n).property.comp ((hd.comp measurable_fst).prodMk (measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply i).comp measurable_snd).prodMk ((hx i.val).comp measurable_fst)))⟩

variable (R : ResearchGame D (Q × I) Y) {d : Ω → D} (hd : Measurable d) {x : ℕ → Ω → I}
  (hx : ∀ n, Measurable (x n))

/-- The game and the rule give the same signals zero through n. -/
theorem along_withInputs {n : ℕ} (w : Ω) (q : Fin n → Q) :
    along (R.withInputs d hd x hx) (w, q) = along R (d w, fun i => (q i, x i.val w)) := rfl

/-- **A record can be recomputed.** Whatever the analyst does, the signals seen
are those of the rule on the data, the actions taken and the inputs used. -/
theorem view_withInputs (A : Analyst Q Y) (n : ℕ) (w : Ω) :
    view (R.withInputs d hd x hx) A n w =
      along R (d w, fun i : Fin n => (action (R.withInputs d hd x hx) A i.val w, x i.val w)) := by
  funext i
  rw [view_eq_signal, (equations _ A w i.val).1]
  rfl

/-- Signal n uses no later input. It is the same in any two worlds with the same
data and the same first n inputs. -/
theorem withInputs_congr {n : ℕ} {w v : Ω} (data : d w = d v) (inputs : ∀ i < n, x i w = x i v)
    (q : Fin n → Q) :
    (R.withInputs d hd x hx n).val (w, q) = (R.withInputs d hd x hx n).val (v, q) := by
  simp only [withInputs, data, fun i : Fin n => inputs i.val i.isLt]

open scoped MeasureTheory in
/-- If input `i` becomes available by time `i+1`, no signal reveals more than is
available. This is the condition `available` of `view_adapted`. -/
theorem available_withInputs {Ω : Type*} {m : MeasurableSpace Ω} (F : MeasureTheory.Filtration ℕ m)
    (R : ResearchGame D (Q × I) Y) {d : Ω → D} (hd : Measurable[m] d) {x : ℕ → Ω → I}
    (hx : ∀ n, Measurable[m] (x n)) (hd' : Measurable[F 0] d)
    (hx' : ∀ n, Measurable[F (n+1)] (x n)) (n : ℕ) :
    Measurable[(F n).prod inferInstance] (R.withInputs d hd x hx n).val := by
  letI : MeasurableSpace Ω := F n
  exact (R n).property.comp (((hd'.mono (F.mono n.zero_le) le_rfl).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd).prodMk
      (((hx' i.val).mono (F.mono i.isLt) le_rfl).comp measurable_fst)))

end Lakatos.ResearchGame
