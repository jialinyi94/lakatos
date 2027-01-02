import Lakatos.Mechanisms.Holdout
import Lakatos.Mechanisms.RandomizedResponse
import LakatosExamples.Rain.Model

/- Two designs for the same rain forecast and the same project risk limit.
The first gets fresh data after each nomination. The second uses one table
both for a noisy diagnostic and for up to three pass/fail tests. -/
namespace RainStudy
open Lakatos LakatosExamples.Rain Lakatos.Mechanisms Lakatos.Leakage
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (μ : Measure Row) [IsProbabilityMeasure μ]

def falsePass (q : ℕ) (u : U) : Prop :=
  test q u = true ∧ accuracy μ q ≤ accuracy μ 0

/-- An analyst chooses a threshold from a signal. Bound the risk
by the leakage factor times the 1% error for a fixed threshold. -/
private theorem selected {Y : Type*} [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {data : Ω → U}
    (law : MeasurePreserving data P (Measure.pi fun _ : Fin 1100 => μ))
    {y : Ω → Y} (hy : Measurable y) (q : Y → ℕ) :
    P {w | falsePass μ (q (y w)) (data w)} ≤
      leakage P (MeasurableSpace.comap data inferInstance) y * (1/100) := by
  let bad (t : ℕ) := data ⁻¹' {u | falsePass μ t u}
  have event (t : ℕ) : MeasurableSet {u | falsePass μ t u} :=
    (Set.to_countable _).measurableSet
  have hb (t : ℕ) : MeasurableSet[MeasurableSpace.comap data inferInstance] (bad t) :=
    ⟨_, event t, rfl⟩
  have fixed (t : ℕ) : P (bad t) ≤ 1/100 := by
    unfold bad
    rw [law.measure_preimage (event t).nullMeasurableSet]
    by_cases h : accuracy μ t ≤ accuracy μ 0
    · simpa only [falsePass, h, and_true] using test_valid μ t h
    · simp [falsePass, h]
  have pick : Measurable[MeasurableSpace.comap y inferInstance] (fun w => q (y w)) :=
    (measurable_of_countable q).comp (comap_measurable y)
  refine le_trans ?_ ((selectionRisk_le_leakage law.measurable.comap_le hy hb fixed).trans
    (min_le_right _ _))
  exact le_iSup₂_of_le (fun w => q (y w)) pick le_rfl

omit [IsProbabilityMeasure P] in
/-- Use one simultaneous bound across the possible report slots. -/
private theorem slots {n : ℕ} (bad : Fin n → Set Ω) {b : ℝ≥0∞}
    (fixed : ∀ i, P (bad i) ≤ b) :
    P {w | ∃ i, w ∈ bad i} ≤ n * b := by
  simpa only [Set.mem_univ, true_and] using
    Lakatos.Selection.any_report (bad := bad) (fun _ => b) (α := n * b)
      fixed (by simp [tsum_fintype]) (fun _ => Set.univ)

/-- Exploration, validation and earlier results can all influence the next
nomination. Each nominee must be independent of its own forward table.
Unused slots may be filled with the always-dry baseline (threshold zero). -/
theorem forward (q : Fin 5 → Ω → ℕ) (data : Fin 5 → Ω → U)
    (hq : ∀ i, Measurable (q i))
    (law : ∀ i, MeasurePreserving (data i) P (Measure.pi fun _ : Fin 1100 => μ))
    (fresh : ∀ i, IndepFun (data i) (q i) P) :
    P {w | ∃ i, falsePass μ (q i w) (data i w)} ≤ 1/20 := by
  let bad (i : Fin 5) := {w | falsePass μ (q i w) (data i w)}
  have fixed (i : Fin 5) : P (bad i) ≤ 1/100 := by
    have ind := (IndepFun_iff_Indep _ _ _).mp (fresh i)
    simpa [bad, leakage_indep (hq i) ind] using selected μ (law i) (hq i) id
  refine (slots bad fixed).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

/-- A useful limit case of the same proof. With five fixed thresholds,
the five tables can even be identical. Report any passing subset. -/
theorem fixed_menu (q : Fin 5 → ℕ) (select : U → Set (Fin 5)) :
    (Measure.pi fun _ : Fin 1100 => μ)
      {u | ∃ i ∈ select u, falsePass μ (q i) u} ≤ 1/20 := by
  refine (measure_mono ?_).trans (forward μ (fun i _ => q i) (fun _ => id)
    (fun _ => measurable_const) (fun _ => MeasurePreserving.id _)
    (fun _ => indepFun_const_right _ _))
  rintro u ⟨i, _, hit⟩
  exact ⟨i, hit⟩

section Hint
variable {data : Ω → U} {coin : Ω → Bool}

/-- A diagnostic about this very table, randomized once. -/
def hint (ask : U → Bool) (data : Ω → U) (coin : Ω → Bool) (w : Ω) : Bool :=
  respond (ask (data w)) (coin w)

theorem hint_measurable (ask : U → Bool) (hd : Measurable data) (hc : Measurable coin) :
    Measurable (hint ask data coin) :=
  (measurable_of_finite fun z : Bool × Bool => respond z.1 z.2).comp
    (((measurable_of_countable ask).comp hd).prodMk hc)

/-- One game. Signal zero is a noisy hint. Each later signal answers one
threshold proposal, with at most `tries` proposals and at most one pass. -/
def hinted (tries : ℕ) (ask : U → Bool) (hd : Measurable data) (hc : Measurable coin) :
    ResearchGame Ω ℕ (Bool ⊕ Bool) :=
  Holdout.game tries 1 (hint_measurable ask hd hc) hd test_measurable

/-- All analysts, including those that choose the next threshold after a failure.
The coin keeps the true bit with probability p ≥ 1/2, independently of the table. -/
theorem hinted_valid (tries : ℕ) (ask : U → Bool)
    (law : MeasurePreserving data P (Measure.pi fun _ : Fin 1100 => μ))
    (hc : Measurable coin) (ind : IndepFun data coin P)
    {p : ℝ≥0∞} (keep : P (coin ⁻¹' {true}) = p) (flip : P (coin ⁻¹' {false}) ≤ p)
    (A : Analyst ℕ (Bool ⊕ Bool)) :
    let G := hinted tries ask law.measurable hc
    P {w | ∃ n, G.signal A (n+1) w = .inr true ∧
        accuracy μ (G.action A n w) ≤ accuracy μ 0} ≤ tries * (2 * p * (1/100)) := by
  let G := hinted tries ask law.measurable hc
  let y := hint ask data coin
  have cost : leakage P (MeasurableSpace.comap data inferInstance) y ≤ 2 * p := by
    have h := respond_le le_rfl law.measurable.comap_le
      ((measurable_of_countable ask).comp (comap_measurable data)) hc
      ((IndepFun_iff_Indep _ _ _).mp ind) keep flip
      (@MeasurableSet.univ _ (MeasurableSpace.comap data inferInstance))
    rw [ProbabilityTheory.cond_univ] at h
    exact h
  -- A pass at i implies that every preceding answer was a failure.
  let q (i : ℕ) (b : Bool) := (A i).val (Holdout.record ∅ b)
  let bad (i : Fin tries) := {w | falsePass μ (q i.val (y w)) (data w)}
  have fixed (i : Fin tries) : P (bad i) ≤ 2 * p * (1/100) :=
    (selected μ law (hint_measurable ask law.measurable hc) (q i.val)).trans
      (mul_le_mul_left cost _)
  refine (measure_mono ?_).trans (slots bad fixed)
  rintro w ⟨n, pass, wrong⟩
  have h := (Holdout.passed_card (m := tries) (k := 1)
    (hx := hint_measurable ask law.measurable hc) (hu := law.measurable)
    (ht := test_measurable) A n w).2 pass
  have empty : Holdout.passed A G n w = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h.2.1))
  have eq : G.action A n w = q n (y w) := by
    change (A n).val (G.view A n w) = _
    have view : G.view A n w = Holdout.record (Holdout.passed A G n w) (y w) :=
      Holdout.view_eq A n w
    rw [view, empty]
  refine ⟨⟨n, h.1⟩, ?_⟩
  change falsePass μ (q n (y w)) (data w)
  rw [← eq]
  exact ⟨h.2.2, wrong⟩

end Hint

/-- Three possible choices under a 5% risk limit. -/
theorem designs :
    (3 : ℝ≥0∞) * (2 * (3/4) * (1/100)) = 9/200 ∧
    (3 : ℝ≥0∞) * (2 * (5/6) * (1/100)) = 1/20 ∧
    (2 : ℝ≥0∞) * (2 * 1 * (1/100)) = 1/25 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num

end RainStudy
