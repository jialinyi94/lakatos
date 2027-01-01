import Lakatos.Inputs
import Lakatos.Leakage.Composition
import Mathlib.Data.Nat.Choose.Bounds

/- A holdout that answers only pass or fail. It stops after `k` passes or after
`m` claims. Later claims may depend on the exploration data and on all replies. -/
namespace Lakatos.Mechanisms.Holdout
open MeasureTheory ProbabilityTheory Leakage
open scoped ENNReal

/-- The reply to claim `n`, from the test results of claims 0 to n. It is a pass
if the test passes, fewer than `m` claims came before, and fewer than `k` of
their tests passed. -/
def reply (m k n : ℕ) (t : Fin (n+1) → Bool) : Bool :=
  decide (n < m ∧ (Finset.univ.filter fun j : Fin n => t j.castSucc).card < k) && t (Fin.last n)

variable {Ω X U Q : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The rule that computes each signal from the exploration data, the holdout
and the claims so far. Signal zero is the exploration data. Signal `n+1` is the
reply to claim `n`. There are no private inputs. -/
def rule (m k : ℕ) {test : Q → U → Bool} (ht : Measurable fun a : Q × U => test a.1 a.2) :
    ResearchGame (X × U) (Q × Unit) (X ⊕ Bool)
  | 0 => ⟨fun a => .inl a.1.1, measurable_inl.comp (measurable_fst.comp measurable_fst)⟩
  | n+1 => ⟨fun a => .inr (reply m k n fun j => test (a.2 j).1 a.1.2),
      measurable_inr.comp ((measurable_of_finite (reply m k n)).comp
        (measurable_pi_lambda _ fun j => ht.comp
          ((measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))))⟩

/-- The rule played with the exploration data and the holdout of each world. -/
def game (m k : ℕ) {explore : Ω → X} (hx : Measurable explore) {hold : Ω → U}
    (hu : Measurable hold) {test : Q → U → Bool} (ht : Measurable fun a : Q × U => test a.1 a.2) :
    ResearchGame Ω Q (X ⊕ Bool) :=
  (rule m k ht).withInputs (fun w => (explore w, hold w)) (hx.prodMk hu) (fun _ _ => ())
    fun _ => measurable_const

/-- The signals when the exploration data are `e` and the claims in `S` passed. -/
def record {n : ℕ} (S : Finset (Fin n)) (e : X) : Fin (n+1) → X ⊕ Bool :=
  Fin.cons (.inl e) fun j => .inr (decide (j ∈ S))

theorem record_measurable {n : ℕ} (S : Finset (Fin n)) :
    Measurable (record S : X → Fin (n+1) → X ⊕ Bool) :=
  measurable_pi_lambda _ (Fin.cases (by simp [record, measurable_inl]) fun j => by simp [record])

variable {m k : ℕ} {explore : Ω → X} {hx : Measurable explore} {hold : Ω → U}
  {hu : Measurable hold} {test : Q → U → Bool} {ht : Measurable fun a : Q × U => test a.1 a.2}
  (A : Analyst Q (X ⊕ Bool))

/-- The claims before `n` that were reported as passed. -/
noncomputable def passed (G : ResearchGame Ω Q (X ⊕ Bool)) (n : ℕ) (w : Ω) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j => G.signal A (j.val+1) w = .inr true

theorem view_eq (n : ℕ) (w : Ω) :
    (game m k hx hu ht).view A n w = record (passed A (game m k hx hu ht) n w) (explore w) := by
  funext i
  rw [ResearchGame.view_eq_signal]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [record, ResearchGame.signal, ResearchGame.view, game, rule,
      ResearchGame.withInputs]
  · simp only [record, Fin.cons_succ, Fin.val_succ]
    obtain ⟨b, hb⟩ : ∃ b, (game m k hx hu ht).signal A (j.val+1) w = .inr b :=
      ⟨_, (ResearchGame.equations (game m k hx hu ht) A w (j.val+1)).1⟩
    rw [hb]
    cases b <;> simp [passed, hb]

/-- At most `k` claims are reported as passed, and fewer than `k` come before a pass. -/
theorem passed_card (n : ℕ) (w : Ω) :
    (passed A (game m k hx hu ht) n w).card ≤ k ∧
    ((game m k hx hu ht).signal A (n+1) w = .inr true →
      n < m ∧ (passed A (game m k hx hu ht) n w).card < k ∧
        test ((game m k hx hu ht).action A n w) (hold w) = true) := by
  classical
  set G := game m k hx hu ht
  let t (i : ℕ) : Bool := test (G.action A i w) (hold w)
  have said (i : ℕ) : G.signal A (i+1) w = .inr true ↔
      (i < m ∧ (Finset.univ.filter fun j : Fin i => t j).card < k) ∧ t i = true := by
    rw [(ResearchGame.equations G A w (i+1)).1]
    simp [G, game, rule, ResearchGame.withInputs, reply, t]
  have less (i : ℕ) : (passed A G i w).card ≤ (Finset.univ.filter fun j : Fin i => t j).card :=
    Finset.card_le_card fun j hj => by
      simp only [passed, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ((said _).mp hj).2
  refine ⟨?_, fun h => ?_⟩
  · induction n with
    | zero => simp [passed]
    | succ n ih =>
      have split : (passed A G (n+1) w).card = (passed A G n w).card +
          if G.signal A (n+1) w = .inr true then 1 else 0 := by
        simp only [passed, Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc,
          Fin.val_last]
        congr!
      rw [split]
      split_ifs with h
      · exact (less n).trans_lt ((said n).mp h).1.2
      · exact ih
  · obtain ⟨⟨h1, h2⟩, h3⟩ := (said n).mp h
    exact ⟨h1, (less n).trans_lt h2, h3⟩

/-- For a fixed record of earlier replies the next claim depends on the
exploration data only. A fixed claim in `bad` passes its test with chance at
most `β`, so the claim chosen from this record does too. -/
theorem fixed_le (ind : IndepFun explore hold P) (hx : Measurable explore) (hu : Measurable hold)
    (ht : Measurable fun a : Q × U => test a.1 a.2) {bad : Set Q} (hb : MeasurableSet bad)
    {β : ℝ≥0∞}
    (valid : ∀ q ∈ bad, P {w | test q (hold w) = true} ≤ β) {n : ℕ} (S : Finset (Fin n)) :
    P {w | (A n).val (record S (explore w)) ∈ bad ∧
      test ((A n).val (record S (explore w))) (hold w) = true} ≤ β := by
  have pick : Measurable fun e : X => (A n).val (record S e) :=
    (A n).property.comp (record_measurable S)
  have hR : MeasurableSet {a : X × U | (A n).val (record S a.1) ∈ bad ∧
      test ((A n).val (record S a.1)) a.2 = true} :=
    ((pick.comp measurable_fst) hb).inter
      ((ht.comp ((pick.comp measurable_fst).prodMk measurable_snd)) (measurableSet_singleton true))
  have := slice_le hx hu ind .univ hR (c := β) fun e => by
    rw [Measure.map_apply hu (measurable_prodMk_left hR)]
    by_cases h : (A n).val (record S e) ∈ bad
    · simpa [Set.preimage, h] using valid _ h
    · simp [Set.preimage, h]
  simpa [Set.preimage] using this

/-- The number of sets of fewer than `k` of `n` claims. -/
theorem card_small (n k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card < k).card =
      ∑ j ∈ Finset.range k, n.choose j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range k)
    fun S hS => by simpa using hS]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.filter_filter, ← Finset.card_fin n, ← Finset.card_powersetCard, Finset.card_fin]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_range.mp hj, h⟩⟩

/-- The chance that claim `n` is in `bad` and passes its test, after one of the
records with fewer than `c` passes. -/
theorem small_le (ind : IndepFun explore hold P) {bad : Set Q} (hb : MeasurableSet bad) {β : ℝ≥0∞}
    (valid : ∀ q ∈ bad, P {w | test q (hold w) = true} ≤ β) (n c : ℕ) :
    P {w | (passed A (game m k hx hu ht) n w).card < c ∧
      (game m k hx hu ht).action A n w ∈ bad ∧
      test ((game m k hx hu ht).action A n w) (hold w) = true} ≤
    (∑ j ∈ Finset.range c, n.choose j : ℕ) * β := by
  rw [← card_small]
  refine le_trans (measure_mono fun w hw => ?_) ((measure_biUnion_finset_le
    (Finset.univ.filter fun S : Finset (Fin n) => S.card < c) _).trans
    ((Finset.sum_le_sum fun S _ => fixed_le A ind hx hu ht hb valid S).trans ?_))
  · obtain ⟨h1, h2, h3⟩ := hw
    have e : (game m k hx hu ht).action A n w =
        (A n).val (record (passed A (game m k hx hu ht) n w) (explore w)) :=
      congrArg (A n).val (view_eq A n w)
    rw [e] at h2 h3
    simp only [Set.mem_iUnion]
    exact ⟨_, by simpa using h1, h2, h3⟩
  · simp

/-- **SparseValidate, one claim.** The claim made after `n` replies is in `bad`
and passes its test with chance at most `β` times the number of records of `n`
replies with at most `k` passes. This counts the test result even if it is not
released. -/
theorem claim_le (ind : IndepFun explore hold P) {bad : Set Q} (hb : MeasurableSet bad) {β : ℝ≥0∞}
    (valid : ∀ q ∈ bad, P {w | test q (hold w) = true} ≤ β) (n : ℕ) :
    P {w | (game m k hx hu ht).action A n w ∈ bad ∧
      test ((game m k hx hu ht).action A n w) (hold w) = true} ≤
    (∑ j ∈ Finset.range (k+1), n.choose j : ℕ) * β := by
  refine le_trans (measure_mono fun w hw => ?_)
    (small_le (m := m) (k := k) (hx := hx) (hu := hu) (ht := ht) A ind hb valid n (k+1))
  exact ⟨Nat.lt_succ_of_le (passed_card A n w).1, hw⟩

theorem sum_choose (m k : ℕ) :
    ∑ n ∈ Finset.range m, ∑ j ∈ Finset.range k, n.choose j =
      ∑ j ∈ Finset.range k, m.choose (j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.choose_succ_succ, add_comm]

/-- **One reported pass.** Claim `n` is in `bad` and is reported as passed with
chance at most `β` times the number of records after which a pass is possible. -/
theorem reported_le (ind : IndepFun explore hold P) {bad : Set Q} (hb : MeasurableSet bad)
    {β : ℝ≥0∞} (valid : ∀ q ∈ bad, P {w | test q (hold w) = true} ≤ β) (n : ℕ) :
    P {w | (game m k hx hu ht).signal A (n+1) w = .inr true ∧
      (game m k hx hu ht).action A n w ∈ bad} ≤ (∑ j ∈ Finset.range k, n.choose j : ℕ) * β := by
  refine le_trans (measure_mono fun w hw => ?_)
    (small_le (m := m) (k := k) (hx := hx) (hu := hu) (ht := ht) A ind hb valid n k)
  obtain ⟨_, h2, h3⟩ := (passed_card A n w).2 hw.1
  exact ⟨h2, hw.2, h3⟩

/-- **Generic holdout, whole interaction.** The chance that any claim in `bad` is
ever reported as passed. -/
theorem any_le (ind : IndepFun explore hold P) {bad : Set Q} (hb : MeasurableSet bad) {β : ℝ≥0∞}
    (valid : ∀ q ∈ bad, P {w | test q (hold w) = true} ≤ β) :
    P {w | ∃ n, (game m k hx hu ht).signal A (n+1) w = .inr true ∧
      (game m k hx hu ht).action A n w ∈ bad} ≤
    (∑ j ∈ Finset.range k, m.choose (j+1) : ℕ) * β := by
  rw [← sum_choose, Nat.cast_sum, Finset.sum_mul]
  refine le_trans (measure_mono fun w hw => ?_) ((measure_biUnion_finset_le (Finset.range m)
    _).trans (Finset.sum_le_sum fun n _ =>
      reported_le (m := m) (k := k) (hx := hx) (hu := hu) (ht := ht) A ind hb valid n))
  obtain ⟨n, h, h'⟩ := hw
  simp only [Set.mem_iUnion]
  exact ⟨n, Finset.mem_range.mpr ((passed_card A n w).2 h).1, h, h'⟩

/-- **Stop at the first pass.** The chance of a false pass is at most `m * β`. -/
theorem first_le (ind : IndepFun explore hold P) {bad : Set Q} (hb : MeasurableSet bad) {β : ℝ≥0∞}
    (valid : ∀ q ∈ bad, P {w | test q (hold w) = true} ≤ β) :
    P {w | ∃ n, (game m 1 hx hu ht).signal A (n+1) w = .inr true ∧
      (game m 1 hx hu ht).action A n w ∈ bad} ≤ m * β := by
  simpa using any_le (m := m) (k := 1) (hx := hx) (hu := hu) (ht := ht) A ind hb valid

theorem count_le (m k : ℕ) : ∑ j ∈ Finset.range k, m.choose (j+1) ≤ m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases k with _ | k
    · simp
    rcases m with _ | m
    · simp
    have h : (m+1).choose (k+1+1) ≤ (m+1)^(k+1) * m := calc
      _ ≤ (m+1).choose (k+1+1) * (k+1+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (m+1).choose (k+1) * (m+1-(k+1)) := Nat.choose_succ_right_eq _ _
      _ ≤ _ := Nat.mul_le_mul (Nat.choose_le_pow _ _) (by omega)
    calc _ ≤ (m+1)^(k+1) + (m+1)^(k+1) * m := add_le_add ih h
      _ = _ := by ring

/-- A simpler and larger bound, `m ^ k * β`. -/
theorem any_le_pow (ind : IndepFun explore hold P) {bad : Set Q} (hb : MeasurableSet bad)
    {β : ℝ≥0∞} (valid : ∀ q ∈ bad, P {w | test q (hold w) = true} ≤ β) :
    P {w | ∃ n, (game m k hx hu ht).signal A (n+1) w = .inr true ∧
      (game m k hx hu ht).action A n w ∈ bad} ≤ (m ^ k : ℕ) * β :=
  (any_le A ind hb valid).trans (by gcongr; exact count_le m k)

end Lakatos.Mechanisms.Holdout
