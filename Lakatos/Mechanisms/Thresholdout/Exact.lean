import Lakatos.Mechanisms.Thresholdout
import Lakatos.Inputs

/- Exact evaluation on rational tables. The public reply is a number or a
refusal. The first draw also supplies the initial threshold, so a replay
needs no hidden file or saved generator state. -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory

abbrev Draw := ℚ × ℚ × ℚ
abbrev Input := ℚ × Draw
abbrev Reply := Unit ⊕ ℚ

def realDraw (u : Draw) : Noise := (u.1, u.2.1, u.2.2)
def realState (s : ℕ × ℚ) : State := (s.1, s.2)
def realReply : Reply → Answer := Sum.map id Rat.cast

/-- The budget branch, strict comparison and answer agree at every step. -/
theorem step_cast (T : ℚ) (s : ℕ × ℚ) (v b : ℚ) (u : Draw) :
    Prod.map realState realReply (step T s v b u) =
      step (T : ℝ) (realState s) v b (realDraw u) := by
  have cmp : (T : ℝ) + s.2 + u.1 < |(v : ℝ) - b| ↔ T + s.2 + u.1 < |v - b| := by norm_cast
  simp only [step, realState, realDraw, cmp]
  split_ifs <;> simp [realState, realReply]

variable {n : ℕ} {X Q : Type*} (φ : Q × X → ℚ) (guess : Q → ℚ) (T : ℚ) (B : ℕ)

private theorem state_cast (s : Fin n → X) (g : ℚ) (u : ℕ → Draw) (v : ℕ → Noise)
    (t : ℕ) (q : Fin t → Q) (eq : ∀ i < t, realDraw (u i) = v i) :
    realState (state φ guess T B t ((s, g, u), q)) =
      state (fun p => (φ p : ℝ)) (fun a => (guess a : ℝ)) T B t ((s, g, v), q) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state, state]
    refine (congrArg Prod.fst (step_cast T _ _ _ _)).trans ?_
    rw [ih _ (fun i hi => eq i (Nat.lt_succ_of_lt hi)), eq t (Nat.lt_succ_self _), mean_cast]

/-- Initial data is just the table. The first component of input zero is
the initial threshold noise. Subsequent first components are ignored. -/
def reply : (t : ℕ) → (Fin n → X) × (Fin t → Q × Input) → Reply
  | 0, _ => .inl ()
  | t+1, a =>
    let u := fun i => if h : i < t+1 then (a.2 ⟨i, h⟩).2.2 else (0, 0, 0)
    let st := state φ guess T B t
      ((a.1, (a.2 0).2.1, u), fun i => (a.2 i.castSucc).1)
    let last := a.2 (Fin.last t)
    (step T st (mean φ a.1 last.1) (guess last.1) last.2.2).2

variable [MeasurableSpace X] [MeasurableSpace Q] [Countable X] [Countable Q]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Q]

abbrev Counts := ℤ × ℤ × ℤ
abbrev Packet := ℤ × Counts
abbrev Stream := ℤ × (ℕ → Counts)

/-- Only the first round needs a draw for the starting threshold. -/
def packet (w : Stream) (i : ℕ) : Packet := (if i = 0 then w.1 else 0, w.2 i)

def scaleInput (h : ℚ) (u : Packet) : Input :=
  (h * u.1, h * u.2.1, h * u.2.2.1, h * u.2.2.2)

/-- The host records integer draws. The step size is fixed for the study. -/
def rule (h : ℚ) : ResearchGame (Fin n → X) (Q × Packet) Reply :=
  fun t => ⟨fun a => reply φ guess T B t (a.1, fun i => ((a.2 i).1, scaleInput h (a.2 i).2)),
    measurable_of_countable _⟩

/-- Every public signal is exactly the signal of the real game on the
embedded tape. No assertion about a noise distribution is needed here. -/
theorem rule_game (h : ℚ) (s : Fin n → X) (u : ℕ → Packet) (t : ℕ) (q : Fin t → Q) :
    let x := fun i => scaleInput h (u i)
    realReply ((rule φ guess T B h t).val (s, fun i => (q i, u i.val))) =
      (game (φ := fun p => (φ p : ℝ)) (guess := fun a => (guess a : ℝ))
        T B (measurable_of_countable _) (measurable_of_countable _) t).val
          ((s, (x 0).1, fun i => realDraw (x i).2), q) := by
  intro x
  cases t with
  | zero => rfl
  | succ t =>
    simp only [rule, reply, game, Fin.val_zero, Fin.val_last]
    refine (congrArg Prod.snd (step_cast T _ _ _ _)).trans ?_
    rw [mean_cast, state_cast φ guess T B s _ _ (fun i => realDraw (x i).2) t _
      (fun i hi => by simp [Nat.lt_succ_of_lt hi, x])]

local instance : MeasurableSingletonClass Answer := by
  constructor
  intro x
  rw [measurableSet_sum_iff]
  exact ⟨(Set.to_countable _).measurableSet,
    ((Set.countable_singleton x).preimage Sum.inr_injective).measurableSet⟩

theorem reply_embedding : MeasurableEmbedding realReply where
  injective := by
    intro x y he
    cases x <;> cases y <;> simp_all [realReply]
  measurable := measurable_id.sumMap (measurable_of_countable _)
  measurableSet_image' := fun {s} _ => ((Set.to_countable s).image _).measurableSet

/-- Extend an analyst of rational answers to real answers. Its behavior off
the image of the embedding has no effect on a run on the grid. -/
noncomputable def liftAnalyst (A : Analyst Q Reply) : Analyst Q Answer :=
  fun t => ⟨fun y => (A t).val (fun i => reply_embedding.invFun (y i)),
    (A t).property.comp (measurable_pi_lambda _ fun i =>
      reply_embedding.measurable_invFun.comp (measurable_pi_apply i))⟩

/-- A full adaptive interaction. The analyst only sees replies, never counts. -/
def play (h : ℚ) : ResearchGame ((Fin n → X) × Stream) Q Reply :=
  (rule φ guess T B h).withInputs Prod.fst measurable_fst
    (fun t w => packet w.2 t) (fun t => by
      unfold packet
      refine Measurable.prodMk ?_
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
      by_cases e : t = 0 <;> simp only [e, if_false, if_true] <;> fun_prop)

theorem play_game (h : ℚ) (s : Fin n → X) (z : Stream) (A : Analyst Q Reply) (t : ℕ) :
    let R := play (n := n) φ guess T B h
    let G := game (n := n) (φ := fun p => (φ p : ℝ)) (guess := fun a => (guess a : ℝ))
      T B (measurable_of_countable _) (measurable_of_countable _)
    let w := (s, ((h : ℝ) * z.1), fun i =>
      ((h : ℝ) * (z.2 i).1, (h : ℝ) * (z.2 i).2.1, (h : ℝ) * (z.2 i).2.2))
    R.action A t (s, z) = G.action (liftAnalyst A) t w ∧
      realReply (R.signal A t (s, z)) = G.signal (liftAnalyst A) t w := by
  intro R G w
  refine G.unique (liftAnalyst A) w (fun i => R.action A i (s, z))
    (fun i => realReply (R.signal A i (s, z))) ?_ ?_ t
  · intro i
    rw [(R.equations A (s,z) i).1]
    refine (rule_game φ guess T B h s (packet z) i (fun j => R.action A j.val (s,z))).trans ?_
    simp only [packet, scaleInput, realDraw, if_true, Rat.cast_mul, Rat.cast_intCast]
    rfl
  · intro i
    rw [(R.equations A (s,z) i).2]
    exact congrArg (A i).val (funext fun j => (reply_embedding.leftInverse_invFun _).symm)

end Lakatos.Mechanisms.Thresholdout
