import Lakatos.Game
import Lakatos.Means
import Lakatos.Privacy
import Lakatos.Privacy.Laplace
import Lakatos.Redraw

/- Thresholdout (Dwork, Feldman, Hardt, Pitassi, Reingold, Roth 2015). The
analyst has a guess for the mean of every query, for example its mean on training
data. The mechanism returns the guess if it is close to the mean on the holdout
table. Otherwise it returns the mean on the table with noise, and this uses one
unit of the budget. It compares with a noisy threshold, and it stops when the
budget is used up. -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The remaining budget, and the current noise of the threshold. -/
abbrev State := ℕ × ℝ

/-- An answer is a number, or a refusal. -/
abbrev Answer := Unit ⊕ ℝ

/-- The noise for one query: for the comparison, for the answer, and for the next
threshold. The last two are used only if the comparison uses budget. -/
abbrev Noise := ℝ × ℝ × ℝ

/-- The table, the noise of the first threshold, and the noise for every query. -/
abbrev World (n : ℕ) (X : Type*) := (Fin n → X) × ℝ × (ℕ → Noise)

/-- One query, with mean `hold` on the table and guess `guess`. -/
def step {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T : K) (st : ℕ × K) (hold guess : K) (w : K × K × K) : (ℕ × K) × (Unit ⊕ K) :=
  if st.1 = 0 then (st, .inl ())
  else if T + st.2 + w.1 < |hold - guess| then ((st.1 - 1, w.2.2), .inr (hold + w.2.1))
  else (st, .inr guess)

theorem step_measurable (T : ℝ) :
    Measurable fun a : State × (ℝ × ℝ) × Noise => step T a.1 a.2.1.1 a.2.1.2 a.2.2 := by
  have h0 : MeasurableSet {a : State × (ℝ × ℝ) × Noise | a.1.1 = 0} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton 0)
  have h1 : MeasurableSet {a : State × (ℝ × ℝ) × Noise |
      T + a.1.2 + a.2.2.1 < |a.2.1.1 - a.2.1.2|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : Measurable fun a : State × (ℝ × ℝ) × Noise => a.1.1 - 1 :=
    (measurable_of_countable fun k : ℕ => k - 1).comp (measurable_fst.comp measurable_fst)
  exact Measurable.ite h0 (by fun_prop)
    (Measurable.ite h1 (by fun_prop) (by fun_prop))

variable {n : ℕ} {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]

section Game
variable {φ : Q × X → ℝ} {guess : Q → ℝ} (T : ℝ) (B : ℕ)

/-- The same recurrence computes the private state in both number systems. -/
def state {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : Q × X → K) (guess : Q → K) (T : K) (B : ℕ) :
    (t : ℕ) → ((Fin n → X) × K × (ℕ → K × K × K)) × (Fin t → Q) → ℕ × K
  | 0, a => (B, a.1.2.1)
  | t+1, a => (step T (state φ guess T B t (a.1, fun i => a.2 i.castSucc))
      (mean φ a.1.1 (a.2 (Fin.last t)))
      (guess (a.2 (Fin.last t))) (a.1.2.2 t)).1

theorem input_measurable (hφ : Measurable φ) (hg : Measurable guess) {t : ℕ}
    (hs : Measurable (state (n := n) φ guess T B t)) :
    Measurable fun a : World n X × (Fin (t+1) → Q) =>
      step T (state φ guess T B t (a.1, fun i => a.2 i.castSucc))
        (mean φ a.1.1 (a.2 (Fin.last t))) (guess (a.2 (Fin.last t))) (a.1.2.2 t) := by
  have hq : Measurable fun a : World n X × (Fin (t+1) → Q) => a.2 (Fin.last t) :=
    (measurable_pi_apply _).comp measurable_snd
  have hp : Measurable fun a : World n X × (Fin (t+1) → Q) => fun i : Fin t => a.2 i.castSucc :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_snd
  have hw : Measurable fun a : World n X × (Fin (t+1) → Q) => a.1.2.2 t :=
    (measurable_pi_apply t).comp (by fun_prop)
  exact (step_measurable T).comp ((hs.comp (measurable_fst.prodMk hp)).prodMk
    ((((mean_measurable hφ).comp ((measurable_fst.comp measurable_fst).prodMk hq)).prodMk
      (hg.comp hq)).prodMk hw))

theorem state_measurable (hφ : Measurable φ) (hg : Measurable guess) :
    (t : ℕ) → Measurable (state (n := n) φ guess T B t)
  | 0 => (measurable_const (a := B)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  | t+1 => (input_measurable T B hφ hg (state_measurable hφ hg t)).fst

/-- Signal zero says nothing. Signal `t+1` is the answer to query `t`. -/
noncomputable def game (hφ : Measurable φ) (hg : Measurable guess) :
    ResearchGame (World n X) Q Answer
  | 0 => ⟨fun _ => .inl (), measurable_const⟩
  | t+1 => ⟨fun a => (step T (state φ guess T B t (a.1, fun i => a.2 i.castSucc))
      (mean φ a.1.1 (a.2 (Fin.last t))) (guess (a.2 (Fin.last t))) (a.1.2.2 t)).2,
    (input_measurable T B hφ hg (state_measurable T B hφ hg t)).snd⟩

end Game

/-- The laws of the three noises of one query. `L b` is the law of noise with scale `b`,
for example `laplace b`. -/
noncomputable def noise (L : ℝ → Measure ℝ) (σ : ℝ) : Measure Noise :=
  (L (4 * σ)).prod ((L σ).prod (L (2 * σ)))

/-- All noise is independent. -/
noncomputable def coins (L : ℝ → Measure ℝ) (σ : ℝ) : Measure (ℝ × (ℕ → Noise)) :=
  (L (2 * σ)).prod (Measure.infinitePi fun _ => noise L σ)

end Lakatos.Mechanisms.Thresholdout
