import Lakatos.Inputs
import Lakatos.Sequential.Bounded
import Lakatos.Sequential.Wealth

/- Estimate the running average of expected gains in predictive accuracy.
The analyst commits both predictions before seeing the shared outcome.
Positive gain means lower loss for the first forecast. -/
namespace Lakatos.Mechanisms.ForecastComparison
open MeasureTheory Sequential
open scoped ENNReal

/-- Observed mean gain, lower and upper confidence limits, in loss units.
The empty record yields three zeros by convention and makes no empirical claim. -/
abbrev Report := ℚ × ℚ × ℚ

/-- Use a smaller rate every time the horizon quadruples, starting at 64.
The grid proof also permits other choices of index. -/
def epoch (n : ℕ) := (n / 16).log2 / 2

def summarize (k : ℕ) {n : ℕ} (d : Fin n → ℚ) : Report :=
  ((∑ i, d i) / n, Bounded.band (Bounded.rate (epoch n)) (k + (epoch n : ℚ)) d)

/-- Exact interpretation of the executable output. -/
def interval (r : Report) : Set ℝ := Set.Icc (r.2.1 : ℝ) (r.2.2 : ℝ)

theorem interval_eq (k : ℕ) {n : ℕ} (d : Fin n → ℚ) :
    interval (summarize k d) =
      let b := Bounded.band (Bounded.rate (epoch n) : ℝ) (k + (epoch n : ℝ))
        (fun i => (d i : ℝ))
      Set.Icc b.1 b.2 := by
  simp only [interval, summarize, Bounded.band, Bounded.endpoint, Bounded.adjust]
  push_cast
  rfl

variable {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]
    (k : ℕ) (loss : X → O → Fraction)
    (hl : Measurable fun a : X × O => loss a.1 a.2)

def gain (q : X × X) (o : O) := (loss q.2 o).val - (loss q.1 o).val

omit [MeasurableSpace X] [MeasurableSpace O] in
theorem gain_bound (q : X × X) (o : O) : |(gain loss q o : ℝ)| ≤ 1 := by
  have h := (loss q.1 o).property
  have g := (loss q.2 o).property
  have b : |gain loss q o| ≤ 1 := by rw [abs_le, gain]; constructor <;> linarith
  exact_mod_cast b

include hl in
theorem gain_measurable : Measurable fun a : (X × X) × O => gain loss a.1 a.2 :=
  (measurable_of_countable fun l : Fraction × Fraction => l.1.val - l.2.val).comp
    ((hl.comp (measurable_fst.snd.prodMk measurable_snd)).prodMk
      (hl.comp (measurable_fst.fst.prodMk measurable_snd)))

def rule (hl : Measurable fun a : X × O => loss a.1 a.2) :
    ResearchGame Unit ((X × X) × O) Report :=
  fun n => ⟨fun a => summarize k fun i => gain loss (a.2 i).1 (a.2 i).2,
    (measurable_of_countable (summarize k (n := n))).comp (measurable_pi_lambda _ fun i =>
      (gain_measurable loss hl).comp ((measurable_pi_apply i).comp measurable_snd))⟩

variable {Ω : Type*} {m : MeasurableSpace Ω}
    (o : ℕ → Ω → O) (ho : ∀ i, Measurable (o i))

def game (hl : Measurable fun a : X × O => loss a.1 a.2) (o : ℕ → Ω → O)
    (ho : ∀ i, Measurable (o i)) : ResearchGame Ω (X × X) Report :=
  (rule k loss hl).withInputs (fun _ => ()) measurable_const o ho

def gains (o : ℕ → Ω → O) (q : ℕ → Ω → X × X) (i : ℕ) (w : Ω) : ℝ :=
  gain loss (q i w) (o i w)

theorem signal_eq (A : Analyst (X × X) Report) (n : ℕ) (w : Ω) :
    let G := game k loss hl o ho
    G.signal A n w = summarize k (fun i : Fin n => gain loss (G.action A i.val w) (o i.val w)) :=
  (ResearchGame.equations _ A w n).1

/-- Use with a larger study. The submissions may depend on any earlier
signals in the study, including results from other mechanisms. -/
theorem stream (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (ho : ∀ i, Measurable[F (i+1)] (o i)) (q : ℕ → Ω → X × X)
    (act : ∀ i, Measurable[F i] (q i)) :
    ConfidenceSequence P (Bounded.target P F (gains loss o q))
      (fun n w => interval ((rule k loss hl n).val
        ((), fun i => (q i.val w, o i.val w)))) (Bounded.risk k) := by
  have hd (i : ℕ) : Measurable[F (i+1)] (gains loss o q i) :=
    (measurable_of_countable fun r : ℚ => (r : ℝ)).comp
      ((gain_measurable loss hl).comp
        (((act i).mono (F.mono i.le_succ) le_rfl).prodMk (ho i)))
  refine (Bounded.grid F _ k (fun n _ => epoch n) hd (fun _ _ => gain_bound loss _ _)).enlarge ?_
  intro n w
  simp only [rule, interval_eq, gains, Set.Subset.rfl]

/-- For every adaptive analyst, one interval covers the running average of
conditional expected gains simultaneously over all prefixes. Each outcome is
revealed by the next step. There is no per-round null hypothesis here. -/
theorem covers (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (ho : ∀ i, Measurable[F (i+1)] (o i)) (A : Analyst (X × X) Report) :
    let G := game k loss hl o fun i => (ho i).mono (F.le _) le_rfl
    ConfidenceSequence P (Bounded.target P F (gains loss o (G.action A)))
      (fun n w => interval (G.signal A n w)) (Bounded.risk k) := by
  intro G
  have act (i : ℕ) : Measurable[F i] (G.action A i) :=
    (A i).property.comp (ResearchGame.view_adapted G A F
      (ResearchGame.available_withInputs F _ _ _ measurable_const ho) i)
  refine (stream k loss hl o P F ho (G.action A) act).enlarge ?_
  intro n w
  rw [show G.signal A n w = _ from signal_eq k loss hl o _ A n w]
  exact Set.Subset.rfl

end Lakatos.Mechanisms.ForecastComparison
