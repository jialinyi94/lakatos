import Lakatos.Selection
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/- How much feedback can be worth when the risk of a wrong claim is limited. The same
feedback is used to solve a task and to choose one claim. -/
namespace Lakatos.Selection
open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Bound
variable {Ω H U : Type*} {F : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace H]
  [MeasurableSpace U] [Countable H] [MeasurableSingletonClass H] [Countable U]
  [MeasurableSingletonClass U] {P : Measure Ω} {bad : H → Set Ω} {right : U → Set Ω}

/-- **Worth needs risk.** Answer `u` solves the task in the worlds `right u`. Suppose
that outside `S` every right answer `u` points to a claim `f u` that is wrong there. Then
the chance to solve the task is at most the chance of `S` plus the risk. -/
theorem choiceValue_le_risk (sub : F ≤ m) (hb : ∀ h, MeasurableSet (bad h)) {S : Set Ω}
    (hS : MeasurableSet S) (f : U → H) (cover : ∀ u, right u ⊆ S ∪ bad (f u)) :
    choiceValue P F (fun u => (right u).indicator 1) ≤ P S + selectionRisk P F bad := by
  refine iSup₂_le fun c hc => ?_
  have hfc : Measurable[F] fun w => f (c w) := (measurable_of_countable f).comp hc
  have cells : {w | w ∈ bad (f (c w))} = ⋃ h, (fun w => f (c w)) ⁻¹' {h} ∩ bad h := by ext; simp
  have hm : MeasurableSet {w | w ∈ bad (f (c w))} := by
    rw [cells]
    exact .iUnion fun h => (sub _ (hfc (measurableSet_singleton h))).inter (hb h)
  calc ∫⁻ w, (right (c w)).indicator 1 w ∂P
      ≤ ∫⁻ w, (S ∪ {w | w ∈ bad (f (c w))}).indicator 1 w ∂P :=
        lintegral_mono fun w => Set.indicator_le_indicator_of_subset
          (fun w' h => (cover (c w) h).imp id id) (fun _ => zero_le) w
    _ = P (S ∪ {w | w ∈ bad (f (c w))}) := lintegral_indicator_one (hS.union hm)
    _ ≤ _ := (measure_union_le _ _).trans (by gcongr; exact le_iSup₂_of_le _ hfc le_rfl)

end Bound

/- ## The best feedback under a risk limit

The task is to name `t w`, a yes or no fact about the world. Claim `h` is wrong in the
worlds of `R` where the fact is `h`. A feedback mechanism is a kernel from worlds to any
type of signals. -/
section Fact
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω) (t : Ω → Bool)
  (R : Set Ω)

/-- The best chance to name the fact from the feedback. -/
noncomputable def worth (K : Kernel Ω Y) : ℝ≥0∞ :=
  choiceValue (P ⊗ₘ K) (MeasurableSpace.comap Prod.snd inferInstance)
    fun u => (Prod.fst ⁻¹' (t ⁻¹' {u})).indicator 1

/-- The greatest chance that one claim chosen from the feedback is wrong. -/
noncomputable def risk (K : Kernel Ω Y) : ℝ≥0∞ :=
  selectionRisk (P ⊗ₘ K) (MeasurableSpace.comap Prod.snd inferInstance)
    fun h => Prod.fst ⁻¹' (R ∩ t ⁻¹' {h})

variable {P t R} [IsProbabilityMeasure P] (ht : Measurable t) (hR : MeasurableSet R)
include ht hR

/-- **No mechanism does better.** -/
theorem worth_le (K : Kernel Ω Y) [IsMarkovKernel K] : worth P t K ≤ P Rᶜ + risk P t R K := by
  refine (choiceValue_le_risk measurable_snd.comap_le (S := Prod.fst ⁻¹' Rᶜ)
    (fun h => measurable_fst (hR.inter (ht (measurableSet_singleton h))))
    (measurable_fst hR.compl) id fun u w hw => ?_).trans_eq ?_
  · by_cases h : w.1 ∈ R
    exacts [.inr ⟨h, hw⟩, .inl h]
  · rw [← Measure.fst_apply hR.compl, Measure.fst_compProd]; rfl

/-- Any feedback, even none, has at least the risk of each fixed claim. -/
theorem fixed_le_risk (K : Kernel Ω Y) [IsMarkovKernel K] (h : Bool) :
    P (R ∩ t ⁻¹' {h}) ≤ risk P t R K := by
  refine le_trans (le_of_eq ?_) (le_selectionRisk h)
  rw [← Measure.fst_apply (hR.inter (ht (measurableSet_singleton h))), Measure.fst_compProd]

omit [IsProbabilityMeasure P] ht hR in
/-- Tell `b` with chance `p`, and the opposite otherwise. -/
noncomputable def answer (p : ℝ≥0∞) (b : Bool) : Measure Bool :=
  p • Measure.dirac b + (1 - p) • Measure.dirac (!b)

/-- Tell the fact truthfully outside `R`, and with chance `p` in `R`. The mechanism
knows `t` and `R`. -/
noncomputable def disclose (p : ℝ≥0∞) : Kernel Ω Bool :=
  letI := Classical.decPred (· ∈ R)
  Kernel.piecewise hR ⟨fun w => answer p (t w), (measurable_of_finite (answer p)).comp ht⟩
    (Kernel.deterministic t ht)

theorem disclose_apply (p : ℝ≥0∞) (w : Ω) (v : Bool) : disclose ht hR p w {v} =
    R.indicator (fun w => if t w = v then p else 1 - p) w +
      Rᶜ.indicator (fun w => if t w = v then 1 else 0) w := by
  classical
  rw [disclose, Kernel.piecewise_apply']
  by_cases h : w ∈ R <;> cases e : t w <;> cases v <;>
    simp [h, e, answer, Kernel.deterministic_apply]

theorem disclose_markov {p : ℝ≥0∞} (hp : p ≤ 1) : IsMarkovKernel (disclose ht hR p) := by
  refine ⟨fun w => ⟨?_⟩⟩
  have : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  rw [this, measure_union (by simp) (measurableSet_singleton _), disclose_apply, disclose_apply]
  by_cases h : w ∈ R <;> cases e : t w <;> simp [Set.indicator, h, e, hp, tsub_add_cancel_of_le]

/-- The chance of signal `v` in the worlds of `R` where the fact is `h`. -/
theorem disclose_cell {p : ℝ≥0∞} (hp : p ≤ 1) (h v : Bool) :
    (P ⊗ₘ disclose ht hR p) (Prod.fst ⁻¹' (R ∩ t ⁻¹' {h}) ∩ Prod.snd ⁻¹' {v}) =
      (if h = v then p else 1 - p) * P (R ∩ t ⁻¹' {h}) := by
  have := disclose_markov ht hR hp
  have hA := hR.inter (ht (measurableSet_singleton h))
  rw [Measure.compProd_apply
      ((measurable_fst hA).inter (measurable_snd (measurableSet_singleton v))),
    ← lintegral_indicator_const hA]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ R ∩ t ⁻¹' {h}
  · have e : Prod.mk w ⁻¹' (Prod.fst ⁻¹' (R ∩ t ⁻¹' {h}) ∩ Prod.snd ⁻¹' {v}) = {v} := by
      ext b; simpa using fun _ => hw
    rw [e, disclose_apply, Set.indicator_of_mem hw]
    have h1 : w ∈ R := hw.1
    have h2 : t w = h := hw.2
    simp [h1, h2]
  · have e : Prod.mk w ⁻¹' (Prod.fst ⁻¹' (R ∩ t ⁻¹' {h}) ∩ Prod.snd ⁻¹' {v}) = ∅ := by
      have none : w ∈ R → t w ≠ h := fun a b => hw ⟨a, b⟩
      ext b; simpa using fun a c => absurd c (none a)
    rw [e, Set.indicator_of_notMem hw, measure_empty]

/-- With both facts equally likely in `R`, telling the truth there with chance
`p ≥ 1/2` has risk exactly `p * P R`. -/
theorem risk_disclose (half : ∀ h, P (R ∩ t ⁻¹' {h}) = P R / 2) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hp' : 1 - p ≤ p) : risk P t R (disclose ht hR p) = p * P R := by
  have := disclose_markov ht hR hp
  rw [risk, selectionRisk_table measurable_snd
    fun h => measurable_fst (hR.inter (ht (measurableSet_singleton h)))]
  simp only [disclose_cell ht hR hp, half, iSup_bool_eq, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, Bool.true_eq_false, if_false]
  rw [max_eq_left (by gcongr), max_eq_right (by gcongr), ← mul_add, ENNReal.add_halves]

/-- The same mechanism solves the task with chance `P Rᶜ + p * P R`. -/
theorem worth_disclose (half : ∀ h, P (R ∩ t ⁻¹' {h}) = P R / 2) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hp' : 1 - p ≤ p) : worth P t (disclose ht hR p) = P Rᶜ + p * P R := by
  have := disclose_markov ht hR hp
  refine le_antisymm ((worth_le ht hR _).trans_eq (by rw [risk_disclose ht hR half hp hp'])) ?_
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le Prod.snd
    (measurable_iff_comap_le.mpr le_rfl) le_rfl)
  have hm : MeasurableSet {w : Ω × Bool | t w.1 = w.2} :=
    measurableSet_eq_fun (ht.comp measurable_fst) measurable_snd
  have e : (fun w : Ω × Bool => (Prod.fst ⁻¹' (t ⁻¹' {w.2})).indicator (1 : Ω × Bool → ℝ≥0∞) w) =
      {w : Ω × Bool | t w.1 = w.2}.indicator 1 := by
    ext w; by_cases h : t w.1 = w.2 <;> simp [Set.indicator, h]
  rw [e, lintegral_indicator_one hm, Measure.compProd_apply hm]
  have e (w : Ω) : disclose ht hR p w (Prod.mk w ⁻¹' {w : Ω × Bool | t w.1 = w.2}) =
      R.indicator (fun _ => p) w + Rᶜ.indicator (fun _ => 1) w := by
    have : Prod.mk w ⁻¹' {w : Ω × Bool | t w.1 = w.2} = {t w} := by ext b; simp [eq_comm]
    rw [this, disclose_apply]
    by_cases h : w ∈ R <;> simp [h]
  rw [lintegral_congr e, lintegral_add_left (measurable_const.indicator hR),
    lintegral_indicator_const hR, lintegral_indicator_const hR.compl, one_mul, add_comm]

/-- **The best feedback under a risk limit.** Let both facts be equally likely in `R`, and
let the limit `α` be between `P R / 2` and `P R`. Then the best chance to solve the task,
over all mechanisms whose risk is at most `α`, is `P Rᶜ + α`. It is reached by telling
the truth outside `R`, and with chance `α / P R` in `R`. -/
theorem best_disclosure (half : ∀ h, P (R ∩ t ⁻¹' {h}) = P R / 2) {α : ℝ≥0∞}
    (low : P R / 2 ≤ α) (high : α ≤ P R) (pos : P R ≠ 0) :
    (∀ (K : Kernel Ω Y) [IsMarkovKernel K], risk P t R K ≤ α → worth P t K ≤ P Rᶜ + α) ∧
      IsMarkovKernel (disclose ht hR (α / P R)) ∧
      risk P t R (disclose ht hR (α / P R)) = α ∧
      worth P t (disclose ht hR (α / P R)) = P Rᶜ + α := by
  have top : P R ≠ ∞ := measure_ne_top _ _
  have hp : α / P R ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
  have back : α / P R * P R = α := ENNReal.div_mul_cancel pos top
  have hp' : 1 - α / P R ≤ α / P R := by
    rw [tsub_le_iff_right, ← ENNReal.add_div, ENNReal.le_div_iff_mul_le (.inl pos) (.inl top),
      one_mul, ← ENNReal.add_halves (P R)]
    gcongr
  refine ⟨fun K _ h => (worth_le ht hR K).trans (by gcongr), disclose_markov ht hR hp,
    ?_, ?_⟩
  · rw [risk_disclose ht hR half hp hp', back]
  · rw [worth_disclose ht hR half hp hp', back]

/-- Below `P R / 2` no mechanism meets the limit. -/
theorem no_mechanism (half : ∀ h, P (R ∩ t ⁻¹' {h}) = P R / 2) {α : ℝ≥0∞} (low : α < P R / 2)
    (K : Kernel Ω Y) [IsMarkovKernel K] : ¬ risk P t R K ≤ α :=
  not_le.mpr (low.trans_le ((half true).ge.trans (fixed_le_risk ht hR K true)))

end Fact
end Lakatos.Selection
