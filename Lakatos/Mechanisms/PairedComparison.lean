import Lakatos.Inputs
import Lakatos.Sequential.Wealth

/- Test whether a candidate forecaster has smaller expected loss than a baseline.
In each round both predict the same outcome. The pair may change from round to
round, and may depend on all earlier evidence. -/
namespace Lakatos.Mechanisms.PairedComparison
open MeasureTheory Sequential
open scoped ENNReal

/-- The difference of two losses, rescaled to lie between 0 and 1. Equal losses
give one half, and a smaller loss for the candidate gives more. -/
def score (candidate baseline : Fraction) : Fraction :=
  ⟨(1 + baseline.val - candidate.val) / 2, by
    have := candidate.2; have := baseline.2; constructor <;> linarith⟩

/-- The evidence grows by the stake times the advantage of the candidate. -/
theorem growth_score (b p q : Fraction) :
    growth (1/2) b (score p q) = 1 + b.val * (q.val - p.val) := by
  simp only [growth, score]; ring

variable {X O : Type*} [MeasurableSpace X] [MeasurableSpace O] {loss : X → O → Fraction}

/-- The action is a candidate and a baseline prediction, with the share staked.
The private input is the outcome that both predict. Signal `n` is the evidence
after `n` outcomes, and signal zero is one. -/
def rule (loss : X → O → Fraction) (hl : Measurable fun a : X × O => loss a.1 a.2) :
    ResearchGame Unit (((X × X) × Fraction) × O) ℚ :=
  fun _ => ⟨fun a => wealth (1/2) fun i =>
      ((a.2 i).1.2, score (loss (a.2 i).1.1.1 (a.2 i).2) (loss (a.2 i).1.1.2 (a.2 i).2)),
    (measurable_of_countable (wealth (1/2))).comp (measurable_pi_lambda _ fun i => by
      have h : Measurable fun a : Unit × (Fin _ → ((X × X) × Fraction) × O) => a.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      exact h.fst.snd.prodMk ((measurable_of_countable fun l : Fraction × Fraction =>
        score l.1 l.2).comp ((hl.comp (h.fst.fst.fst.prodMk h.snd)).prodMk
          (hl.comp (h.fst.fst.snd.prodMk h.snd)))))⟩

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The rule played with the outcomes `o 0, o 1, ...`. -/
def game (loss : X → O → Fraction) (hl : Measurable fun a : X × O => loss a.1 a.2)
    (o : ℕ → Ω → O) (ho : ∀ n, Measurable (o n)) : ResearchGame Ω ((X × X) × Fraction) ℚ :=
  (rule loss hl).withInputs (fun _ => ()) measurable_const o ho

/-- How much more the candidate of round `n` loses than the baseline of round `n`. -/
def excess (loss : X → O → Fraction) (o : ℕ → Ω → O) (G : ResearchGame Ω ((X × X) × Fraction) ℚ)
    (A : Analyst ((X × X) × Fraction) ℚ) (n : ℕ) (w : Ω) : ℝ :=
  (loss (G.action A n w).1.1 (o n w)).val - (loss (G.action A n w).1.2 (o n w)).val

variable {P : Measure Ω} [IsProbabilityMeasure P] {hl : Measurable fun a : X × O => loss a.1 a.2}
  {o : ℕ → Ω → O} (F : Filtration ℕ m) (ho : ∀ n, Measurable[F (n+1)] (o n))
  (A : Analyst ((X × X) × Fraction) ℚ)

theorem signal_eq (ho : ∀ n, Measurable (o n)) (n : ℕ) (w : Ω) :
    let G := game loss hl o ho
    G.signal A n w = wealth (1/2) fun i : Fin n => ((G.action A i.val w).2,
      score (loss (G.action A i.val w).1.1 (o i.val w))
        (loss (G.action A i.val w).1.2 (o i.val w))) :=
  (ResearchGame.equations _ A w n).1

/-- The pair and the stake are chosen before the outcome is available. -/
theorem action_measurable (n : ℕ) :
    Measurable[F n] ((game loss hl o fun n => (ho n).mono (F.le _) le_rfl).action A n) :=
  (A n).property.comp (ResearchGame.view_adapted _ A F
    (ResearchGame.available_withInputs F _ _ _ measurable_const ho) n)

private theorem losses_measurable (n : ℕ) :
    let G := game loss hl o fun n => (ho n).mono (F.le _) le_rfl
    Measurable[F (n+1)] fun w =>
      (loss (G.action A n w).1.1 (o n w), loss (G.action A n w).1.2 (o n w)) := by
  have h := (action_measurable (hl := hl) F ho A n).mono (F.mono n.le_succ) le_rfl
  exact (hl.comp (h.fst.fst.prodMk (ho n))).prodMk (hl.comp (h.fst.snd.prodMk (ho n)))

private theorem score_null (n : ℕ)
    (null : 0 ≤ᵐ[P]
      P[excess loss o (game loss hl o fun n => (ho n).mono (F.le _) le_rfl) A n | F n]) :
    let G := game loss hl o fun n => (ho n).mono (F.le _) le_rfl
    P[fun w => ((score (loss (G.action A n w).1.1 (o n w))
      (loss (G.action A n w).1.2 (o n w))).val : ℝ) | F n] ≤ᵐ[P] fun _ => ((1/2 : ℚ) : ℝ) := by
  intro G
  have hm : Measurable[m] (excess loss o G A n) :=
    (measurable_of_countable fun l : Fraction × Fraction => (l.1.val : ℝ) - l.2.val).comp
      ((losses_measurable F ho A n).mono (F.le _) le_rfl)
  have int : Integrable (excess loss o G A n) P :=
    .of_bound hm.aestronglyMeasurable 1 (.of_forall fun w => by
      have h (l : Fraction) : (0:ℝ) ≤ l.val ∧ (l.val:ℝ) ≤ 1 :=
        ⟨by exact_mod_cast l.2.1, by exact_mod_cast l.2.2⟩
      rw [Real.norm_eq_abs, abs_le, excess]
      have := h (loss (G.action A n w).1.1 (o n w))
      have := h (loss (G.action A n w).1.2 (o n w))
      constructor <;> linarith)
  have e : (fun w => ((score (loss (G.action A n w).1.1 (o n w))
      (loss (G.action A n w).1.2 (o n w))).val : ℝ)) =
      (fun _ => (1/2 : ℝ)) - (1/2 : ℝ) • excess loss o G A n := by
    ext w; simp only [score, excess, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [e]
  filter_upwards [condExp_sub (integrable_const (1/2 : ℝ)) (int.smul (1/2 : ℝ)) (F n),
    condExp_smul (1/2 : ℝ) (excess loss o G A n) (μ := P) (F n), null] with w h1 h2 h3
  rw [h1, Pi.sub_apply, h2, condExp_const (F.le n)]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3 ⊢
  push_cast
  linarith

/-- **Look after every outcome.** Suppose that in every round, given the past, the
candidate the analyst submits has expected loss at least that of the baseline
submitted with it. Then the chance that the evidence ever reaches `1 / α` is at
most `α`. The hypothesis concerns the pairs submitted, not two fixed models. -/
theorem crosses_le
    (null : ∀ n, 0 ≤ᵐ[P]
      P[excess loss o (game loss hl o fun n => (ho n).mono (F.le _) le_rfl) A n | F n]) (α : ℚ) :
    P {w | ∃ n, 1 ≤ α * (game loss hl o fun n => (ho n).mono (F.le _) le_rfl).signal A n w} ≤
      ENNReal.ofReal α := by
  simp only [signal_eq]
  exact wealth_crosses_le (by norm_num) (fun n => (action_measurable F ho A n).snd)
    (fun n => (measurable_of_countable fun l : Fraction × Fraction => score l.1 l.2).comp
      (losses_measurable F ho A n)) (fun n => score_null F ho A n (null n)) α

/-- The evidence has mean at most one after any fixed number of outcomes. -/
theorem mean_le
    (null : ∀ n, 0 ≤ᵐ[P]
      P[excess loss o (game loss hl o fun n => (ho n).mono (F.le _) le_rfl) A n | F n]) (n : ℕ) :
    ∫⁻ w, ENNReal.ofReal ((game loss hl o fun n => (ho n).mono (F.le _) le_rfl).signal A n w) ∂P ≤
      1 := by
  simp only [signal_eq]
  exact wealth_mean_le (by norm_num) (fun n => (action_measurable F ho A n).snd)
    (fun n => (measurable_of_countable fun l : Fraction × Fraction => score l.1 l.2).comp
      (losses_measurable F ho A n)) (fun n => score_null F ho A n (null n)) n

end Lakatos.Mechanisms.PairedComparison
