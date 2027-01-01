import Lakatos.Mechanisms.Thresholdout.Exact
import Lakatos.Mechanisms.Thresholdout.Tapes
import Lakatos.Mechanisms.Thresholdout.Discrete

/- Relate the exact rational transcript, for every adaptive analyst, to
the privacy and accuracy results on the real-valued grid game. -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory ProbabilityTheory ResearchGame ByteSampler
open scoped ENNReal

variable {n : ℕ} {c : Byte} (hn : 0 < n) (hc : 0 < c.val)

theorem chance_pos (hc : 0 < c.val) : 0 < (chance c : ℝ) := by
  change 0 < q c
  unfold q
  positivity

include hc hn in
/-- Initial noise and the whole stream of fresh inputs have the joint
law used in the statistical theorems. -/
theorem noise_law :
    MeasurePreserving (toNoise (1 / (n : ℝ)) ∘ drawAll c) sourceLaw
      (coins (gridNoise (1 / n)) (gridScale (1 / n) (chance c))) :=
  (toNoise_law (q := chance c) (by positivity) (chance_pos hc) (q_lt c)).comp (drawAll_law c)

variable {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] [Countable X] [Countable Q]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Q]
  {φ : Q × X → ℚ} (guess : Q → ℚ) (A : Analyst Q Reply)
  (binary : ∀ p, φ p = 0 ∨ φ p = 1)

/-- The executable game in units of one row. -/
def onTable (n : ℕ) (φ : Q × X → ℚ) (guess : Q → ℚ) (T : ℚ) (B : ℕ) :=
  play (n := n) φ guess T B (1/n)

omit [MeasurableSpace X] [MeasurableSpace Q] [Countable X] [Countable Q]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Q] in
private theorem bits_real (binary : ∀ p, φ p = 0 ∨ φ p = 1) (p : Q × X) :
    (φ p : ℝ) = 0 ∨ (φ p : ℝ) = 1 := by exact_mod_cast binary p

include hn hc binary

/-- Replacing one row bounds the probability ratio for every public
transcript event. Private counts are excluded from the transcript. -/
theorem private_bytes (T : ℚ) (B t : ℕ) (s : Fin n → X) (i : Fin n) (a : X)
    (E : Set (Fin (t+1) → Reply)) (he : MeasurableSet E) :
    let G := onTable n φ guess T B
    sourceLaw {w | G.view A t (s, drawAll c w) ∈ E} ≤
      ENNReal.ofReal (Real.exp (8 * B * Real.log (1 / q c))) *
        sourceLaw {w | G.view A t (Function.update s i a, drawAll c w) ∈ E} := by
  intro G
  let h := 1 / (n : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hf : Measurable (fun p => (φ p : ℝ)) := measurable_of_countable _
  have hg : Measurable (fun a => (guess a : ℝ)) := measurable_of_countable _
  let Y := game (n := n) T B hf hg
  let D := fun y : Fin (t+1) → Answer => fun j => reply_embedding.invFun (y j)
  have hd : Measurable D := measurable_pi_lambda _ fun j =>
    reply_embedding.measurable_invFun.comp (measurable_pi_apply j)
  have eq (r : Fin n → X) : sourceLaw {w | G.view A t (r, drawAll c w) ∈ E} =
      record (n := n) T B hf hg (liftAnalyst A) (gridNoise h) (gridScale h (chance c)) t r
        (D ⁻¹' E) := by
    have mp := noise_law hn hc
    let V := fun x => Y.view (liftAnalyst A) t (r, x)
    have hv : Measurable V := (Y.view_measurable _ t).comp measurable_prodMk_left
    have hz : MeasurableSet (V ⁻¹' (D ⁻¹' E)) := hv (hd he)
    rw [record_apply T B hf hg _ (gridNoise_shifts hh)
      (gridScale_pos hh (chance_pos hc) (q_lt c)) _ _ (hd he)]
    change _ = ∫⁻ x, (D ⁻¹' E).indicator (fun _ => 1) (V x) ∂coins (gridNoise h) _
    rw [lintegral_indicator_const_comp hv (hd he) 1, one_mul,
      ← mp.measure_preimage hz.nullMeasurableSet]
    apply congrArg sourceLaw
    ext w
    change G.view A t (r, drawAll c w) ∈ E ↔ D (V (toNoise h (drawAll c w))) ∈ E
    have same : D (V (toNoise h (drawAll c w))) = G.view A t (r, drawAll c w) := by
      funext j
      change reply_embedding.invFun (Y.view (liftAnalyst A) t (r, toNoise h (drawAll c w)) j) = _
      rw [view_eq_signal, view_eq_signal]
      have h' := (play_game φ guess T B (1/n) r (drawAll c w) A j.val).2
      push_cast at h'
      exact (congrArg reply_embedding.invFun h'.symm).trans (reply_embedding.leftInverse_invFun _)
    rw [same]
  rw [eq, eq]
  exact (record_private_grid hf hg (liftAnalyst A) T B hn (chance_pos hc)
    (q_lt c) (bits_real binary) t s i a _ (hd he)).trans_eq (add_zero _)

/-- Accuracy for the executable replies, simultaneously for adaptive
queries. Count a refusal as a failure while the guarantee is in force. -/
theorem accurate_bytes (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} {τ : ℚ} {m B : ℕ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hm : 0 < m) (hB : 0 < B)
    (rows : 24 * Real.log (4 * m / β) ≤ n * τ * Real.log (1 / q c))
    (budget : 64 * B * Real.log (1 / q c) ≤ τ) :
    let R := onTable n φ guess (3*τ/4) B
    let loss := population (fun p => (φ p : ℝ)) μ
    let runAt := fun w : (Fin n → X) × Source => (w.1, drawAll c w.2)
    ((Measure.pi fun _ : Fin n => μ).prod sourceLaw).real
      {w | ∃ i < m,
        (∑ j ∈ Finset.range (i+1), if (τ : ℝ) / 2 <
          |loss (R.action A j (runAt w)) - guess (R.action A j (runAt w))| then 1 else 0) < B ∧
        ¬ ∃ r, R.signal A (i+1) (runAt w) = .inr r ∧
          |(r : ℝ) - loss (R.action A i (runAt w))| < τ} ≤ β := by
  intro R loss runAt
  have hf : Measurable (fun p => (φ p : ℝ)) := measurable_of_countable _
  have hg : Measurable (fun a => (guess a : ℝ)) := measurable_of_countable _
  let Y := game (n := n) (3*(τ : ℝ)/4) B hf hg
  have prob := accurate_grid hf hg (liftAnalyst A) μ hn (chance_pos hc) (q_lt c)
    (τ := (τ : ℝ)) (by exact_mod_cast hτ) (by exact_mod_cast hτ') hβ hβ'
    hm hB (bits_real binary) rows budget
  have mp := (MeasurePreserving.id (Measure.pi fun _ : Fin n => μ)).prod (noise_law hn hc)
  have := Measure.isProbabilityMeasure_map mp.measurable.aemeasurable
    (μ := (Measure.pi fun _ : Fin n => μ).prod sourceLaw)
  rw [mp.map_eq] at this
  haveI : IsProbabilityMeasure (law (gridNoise (1 / n)) μ n (gridScale (1 / n) (chance c))) := this
  refine le_trans ?_ prob
  unfold Measure.real
  refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono ?_).trans
    (mp.measure_preimage_le _))
  rintro ⟨s,w⟩ ⟨i, hi, below, fail⟩
  let z := (s, toNoise (1 / (n:ℝ)) (drawAll c w))
  have same (j : ℕ) :
      R.action A j (s, drawAll c w) = Y.action (liftAnalyst A) j z ∧
      realReply (R.signal A j (s, drawAll c w)) = Y.signal (liftAnalyst A) j z := by
    have e := play_game φ guess (3*τ/4) B (1/n) s (drawAll c w) A j
    push_cast at e
    exact e
  refine ⟨i, hi, ?_, ?_⟩
  · simp only [runAt, fun j => (same j).1] at below
    exact below
  · rintro ⟨r, hr, hclose⟩
    change Y.signal (liftAnalyst A) (i+1) z = .inr r at hr
    rw [← (same _).2] at hr
    cases er : R.signal A (i+1) (s, drawAll c w) with
    | inl a => simp [er, realReply] at hr
    | inr v =>
      simp only [er, realReply, Sum.map_inr, Sum.inr.injEq] at hr
      apply fail
      refine ⟨v, er, ?_⟩
      change |(v : ℝ) - loss (R.action A i (s, drawAll c w))| < τ
      rw [hr, (same i).1]
      exact hclose

end Lakatos.Mechanisms.Thresholdout
