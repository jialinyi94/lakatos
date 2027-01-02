import Lakatos.Inputs
import Lakatos.Sequential.Catoni

/- Compare an unknown mean with numbers the analyst picks. Observations may be
unbounded. The conditional mean is fixed and the conditional variance is bounded by `v`. After
every observation the analyst learns whether the mean is now shown to be above
`lo`, and whether it is shown to be below `hi`. The guarantee holds for every
way of tuning, choosing `lo` and `hi`, and stopping. -/
namespace Lakatos.Mechanisms.CatoniMean
open MeasureTheory Sequential Sequential.Catoni
open scoped ENNReal

/-- How strongly the next observation counts. Small values suit long studies. -/
abbrev Tuning := {l : ℚ // 0 ≤ l}

/-- The tuning for the next observation, then the two numbers `lo` and `hi`. -/
abbrev Question := Tuning × ℚ × ℚ

/-- The record a question and observation leave behind. -/
def entries {n : ℕ} (a : Fin n → Question × ℚ) : Fin n → ℚ × ℚ :=
  fun i => ((a i).1.1.val, (a i).2)

/-- The action is a question and the private input is the observation. Signal
`n+1` answers the latest question from all `n+1` observations. The first entry
says that the mean is above `lo` and the second that it is below `hi`. Signal
zero makes no claim. A `false` also makes no claim. -/
def rule (α v : ℚ) : ResearchGame Unit (Question × ℚ) (Bool × Bool)
  | 0 => ⟨fun _ => (false, false), measurable_const⟩
  | n+1 => ⟨fun a =>
      let q := (a.2 (Fin.last n)).1
      (decide (Above α v q.2.1 (entries a.2)), decide (Below α v q.2.2 (entries a.2))),
      measurable_of_countable _⟩

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The rule played with the observations `x 0, x 1, ...`. -/
def game (α v : ℚ) (x : ℕ → Ω → ℚ) (hx : ∀ n, Measurable (x n)) :
    ResearchGame Ω Question (Bool × Bool) :=
  (rule α v).withInputs (fun _ => ()) measurable_const x hx

variable {P : Measure Ω} [IsProbabilityMeasure P] {α v : ℚ} {μ : ℝ} {x : ℕ → Ω → ℚ}

theorem signal_succ (hx : ∀ n, Measurable (x n)) (A : Analyst Question (Bool × Bool)) (n : ℕ)
    (w : Ω) :
    let G := game α v x hx
    let h := record (fun n w => (G.action A n w).1.val) x (n+1) w
    G.signal A (n+1) w = (decide (Above α v (G.action A n w).2.1 h),
      decide (Below α v (G.action A n w).2.2 h)) :=
  (ResearchGame.equations _ A w (n+1)).1

/-- The analyst asks before the observation is available. -/
theorem question_measurable (F : Filtration ℕ m) (hx : ∀ n, Measurable[F (n+1)] (x n))
    (A : Analyst Question (Bool × Bool)) (n : ℕ) :
    Measurable[F n] ((game α v x fun n => (hx n).mono (F.le _) le_rfl).action A n) :=
  (A n).property.comp (ResearchGame.view_adapted _ A F
    (ResearchGame.available_withInputs F _ _ _ measurable_const hx) n)

/-- **The chance of ever giving a wrong answer is at most `α`.** Given the past,
each observation must have the same mean `μ` and variance at most `v`. Questions
may depend on all earlier signals, and there may be infinitely many. -/
theorem wrong_le (F : Filtration ℕ m) (hx : ∀ n, Measurable[F (n+1)] (x n))
    (M : ∀ n, Moments P (F n) (fun w => (x n w : ℝ)) μ v) (A : Analyst Question (Bool × Bool)) :
    let G := game α v x fun n => (hx n).mono (F.le _) le_rfl
    P {w | ∃ n, ((G.signal A (n+1) w).1 = true ∧ μ ≤ (G.action A n w).2.1) ∨
      ((G.signal A (n+1) w).2 = true ∧ ((G.action A n w).2.2 : ℝ) ≤ μ)} ≤ ENNReal.ofReal α := by
  intro G
  refine (measure_mono ?_).trans (never_wrong hx M (l := fun n w => (G.action A n w).1.val)
    (fun n => measurable_subtype_coe.comp (question_measurable F hx A n).fst)
    (fun n w => (G.action A n w).1.2) α)
  rintro w ⟨n, h⟩
  rw [signal_succ] at h
  rcases h with ⟨h, le⟩ | ⟨h, le⟩
  · exact ⟨n+1, _, .inl ⟨of_decide_eq_true h, le⟩⟩
  · exact ⟨n+1, _, .inr ⟨of_decide_eq_true h, le⟩⟩

end Lakatos.Mechanisms.CatoniMean
