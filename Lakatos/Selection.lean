import Lakatos.Coarsen
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Function.FactorsThrough

/- How much an analyst can gain, or how often an analyst can be wrong, by
choosing after seeing feedback. The feedback enters only as the information
available at the choice. -/
namespace Lakatos.Selection
open MeasureTheory
open scoped ENNReal

variable {Ω H : Type*} {F K : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace H]

/-- The best expected gain from choosing one option with the information in `F`.
Option h yields `gain h w` in world w. The choice must be measurable in `F`. -/
noncomputable def choiceValue (P : Measure[m] Ω) (F : MeasurableSpace Ω)
    (gain : H → Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ c : Ω → H, ⨆ (_ : Measurable[F] c), ∫⁻ w, gain (c w) w ∂P

/-- The greatest chance that one claim, chosen with the information in `F`, is
wrong. Claim h is wrong in the worlds `bad h`. This covers a single choice. For
several reports see `any_report`. -/
noncomputable def selectionRisk (P : Measure[m] Ω) (F : MeasurableSpace Ω)
    (bad : H → Set Ω) : ℝ≥0∞ :=
  ⨆ c : Ω → H, ⨆ (_ : Measurable[F] c), P {w | w ∈ bad (c w)}

variable {P : Measure Ω} {gain : H → Ω → ℝ≥0∞} {bad : H → Set Ω}

/-- The risk is the value to someone who gains one whenever the claim is wrong.
Measurability matters: otherwise the integral can be smaller than the risk. -/
theorem selectionRisk_eq_choiceValue [Countable H] [MeasurableSingletonClass H] (sub : F ≤ m)
    (hb : ∀ h, MeasurableSet (bad h)) :
    selectionRisk P F bad = choiceValue P F fun h => (bad h).indicator 1 := by
  refine iSup_congr fun c => iSup_congr fun hc => ?_
  have cells : {w | w ∈ bad (c w)} = ⋃ h, c ⁻¹' {h} ∩ bad h := by ext; simp
  have hm : MeasurableSet {w | w ∈ bad (c w)} := by
    rw [cells]
    exact .iUnion fun h => (sub _ (hc (measurableSet_singleton h))).inter (hb h)
  rw [← lintegral_indicator_one hm]
  rfl

/-- More information never lowers the value of a choice. -/
theorem choiceValue_mono (le : F ≤ K) : choiceValue P F gain ≤ choiceValue P K gain :=
  iSup_mono fun _ => iSup_mono' fun hc => ⟨hc.mono le le_rfl, le_rfl⟩

/-- More information never lowers the risk. -/
theorem selectionRisk_mono (le : F ≤ K) : selectionRisk P F bad ≤ selectionRisk P K bad :=
  iSup_mono fun _ => iSup_mono' fun hc => ⟨hc.mono le le_rfl, le_rfl⟩

theorem le_selectionRisk (h : H) : P (bad h) ≤ selectionRisk P F bad :=
  le_iSup₂_of_le (fun _ => h) measurable_const le_rfl

theorem selectionRisk_le_union : selectionRisk P F bad ≤ P (⋃ h, bad h) :=
  iSup₂_le fun c _ => measure_mono fun w hw => Set.mem_iUnion.mpr ⟨c w, hw⟩

omit [MeasurableSpace H] in
/-- Any number of reports. Suppose each claim of a fixed countable family has
its own error bound, and the bounds add up to at most `α`. Then whichever claims
`R w` are reported, and however they were chosen, the chance that any of them is
wrong is at most `α`. `R` need not be measurable. The bound is then on the outer
measure. -/
theorem any_report [Countable H] (b : H → ℝ≥0∞) {α : ℝ≥0∞} (fixed : ∀ h, P (bad h) ≤ b h)
    (total : ∑' h, b h ≤ α) (R : Ω → Set H) : P {w | ∃ h ∈ R w, w ∈ bad h} ≤ α := by
  refine (measure_mono ?_).trans
    ((measure_iUnion_le bad).trans ((ENNReal.tsum_le_tsum fixed).trans total))
  rintro w ⟨h, _, hw⟩
  exact Set.mem_iUnion.mpr ⟨h, hw⟩

section Game
variable {Q Y Z : Type*} [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableSpace Z]
variable (G : ResearchGame Ω Q Y) (k : Analyst Z Y) (n : ℕ)

/-- Showing less never helps the best analyst choose in round n. -/
theorem choiceValue_coarsen :
    ⨆ B, choiceValue P ((G.coarsen k).info B n) gain ≤ ⨆ A, choiceValue P (G.info A n) gain :=
  iSup_le fun B => le_iSup_of_le (ResearchGame.simulate k B)
    (choiceValue_mono (G.info_coarsen_le k B n))

/-- Showing less never raises the greatest risk of a choice in round n. -/
theorem selectionRisk_coarsen :
    ⨆ B, selectionRisk P ((G.coarsen k).info B n) bad ≤ ⨆ A, selectionRisk P (G.info A n) bad :=
  iSup_le fun B => le_iSup_of_le (ResearchGame.simulate k B)
    (selectionRisk_mono (G.info_coarsen_le k B n))

end Game

/- ## Exact values

`P⁻[g|F]` is Mathlib's conditional expectation for nonnegative functions. -/
section Exact
variable [Countable H] [MeasurableSingletonClass H]

/-- On each cell of the choice, a gain and its conditional mean integrate to the
same amount. -/
private theorem integral_choice [IsFiniteMeasure P] (sub : F ≤ m) {c : Ω → H}
    (hc : Measurable[F] c) :
    ∫⁻ w, gain (c w) w ∂P = ∫⁻ w, (P⁻[gain (c w)|F]) w ∂P := by
  have cell (h : H) : MeasurableSet[F] (c ⁻¹' {h}) := hc (measurableSet_singleton h)
  have cover : (⋃ h, c ⁻¹' {h}) = Set.univ := by ext; simp
  have disj : Pairwise (Function.onFun Disjoint fun h => c ⁻¹' {h}) := fun u v ne =>
    Set.disjoint_left.mpr fun _ a b => ne (a.symm.trans b)
  have sum (f : Ω → ℝ≥0∞) : ∫⁻ w, f w ∂P = ∑' h, ∫⁻ w in c ⁻¹' {h}, f w ∂P := by
    rw [← lintegral_iUnion (fun h => sub _ (cell h)) disj, cover, setLIntegral_univ]
  rw [sum, sum]
  refine tsum_congr fun h => ?_
  rw [setLIntegral_congr_fun (sub _ (cell h)) (g := gain h)
      fun w hw => by simp only [show c w = h from hw],
    setLIntegral_congr_fun (f := fun w => (P⁻[gain (c w)|F]) w) (sub _ (cell h))
      (g := P⁻[gain h|F]) fun w hw => by simp only [show c w = h from hw],
    setLIntegral_condLExp sub P _ (cell h)]

/-- **The value of a choice.** In each world take the option with the greatest
conditional mean gain, then average. This holds for any feedback, finite or not.
With infinitely many options the supremum need not be reached by any choice. -/
theorem choiceValue_eq [Nonempty H] [IsFiniteMeasure P] (sub : F ≤ m) :
    choiceValue P F gain = ∫⁻ w, ⨆ h, (P⁻[gain h|F]) w ∂P := by
  classical
  let v h := P⁻[gain h|F]
  have hv h : Measurable[F] (v h) := measurable_condLExp _ _ _
  refine le_antisymm (iSup₂_le fun c hc => ?_) ?_
  · rw [integral_choice sub hc]
    exact lintegral_mono fun w => le_iSup (fun h => v h w) (c w)
  -- The best of the first n options is a measurable choice, and improves with n.
  obtain ⟨e, he⟩ := exists_surjective_nat H
  let best : ℕ → Ω → H := fun n => n.rec (fun _ => e 0)
    fun k b w => if v (b w) w < v (e (k+1)) w then e (k+1) else b w
  have joint {c : Ω → H} (hc : Measurable[F] c) : Measurable[F] fun w => v (c w) w := by
    letI := F
    exact (measurable_from_prod_countable_left (f := fun q : Ω × H => v q.2 q.1) hv).comp
      (measurable_id.prodMk hc)
  have hbest n : Measurable[F] (best n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact Measurable.ite (measurableSet_lt (joint ih) (hv _)) measurable_const ih
  have step n w : v (best (n+1) w) w = max (v (best n w) w) (v (e (n+1)) w) := by
    change v (if _ then _ else _) w = _
    split_ifs with h
    · exact (max_eq_right h.le).symm
    · exact (max_eq_left (not_lt.mp h)).symm
  have mono : Monotone fun n w => v (best n w) w :=
    monotone_nat_of_le_succ fun n w => (le_max_left _ _).trans (step n w).ge
  have top w : ⨆ h, v h w ≤ ⨆ n, v (best n w) w := iSup_le fun h => by
    obtain ⟨n, rfl⟩ := he h
    refine le_iSup_of_le n ?_
    cases n with
    | zero => exact le_rfl
    | succ n => exact (le_max_right _ _).trans (step n w).ge
  calc _ ≤ ∫⁻ w, ⨆ n, v (best n w) w ∂P := lintegral_mono top
    _ = ⨆ n, ∫⁻ w, v (best n w) w ∂P :=
        lintegral_iSup (fun n => (joint (hbest n)).mono sub le_rfl) mono
    _ ≤ _ := iSup_le fun n => by
        rw [← integral_choice sub (hbest n)]
        exact le_iSup₂_of_le (best n) (hbest n) le_rfl

/-- With no information, the value is that of the best fixed option. -/
theorem choiceValue_bot [Nonempty H] [IsProbabilityMeasure P] :
    choiceValue P ⊥ gain = ⨆ h, ∫⁻ w, gain h w ∂P := by
  rw [choiceValue_eq bot_le]
  simp [condLExp_bot]

/-- If all gains are visible, the value is the mean of the greatest gain. -/
theorem choiceValue_visible [Nonempty H] [IsFiniteMeasure P] (sub : F ≤ m)
    (hg : ∀ h, Measurable[F] (gain h)) : choiceValue P F gain = ∫⁻ w, ⨆ h, gain h w ∂P := by
  rw [choiceValue_eq sub]
  simp only [fun h => condLExp_eq_self sub P (hg h)]

/-- Feedback `y` with countably many values. For each value take the best option
there, then add. -/
theorem choiceValue_table [Nonempty H] [IsFiniteMeasure P] {Y : Type*} [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] {y : Ω → Y} (hy : Measurable y) :
    choiceValue P (MeasurableSpace.comap y inferInstance) gain =
      ∑' v, ⨆ h, ∫⁻ w in y ⁻¹' {v}, gain h w ∂P := by
  have sub := hy.comap_le
  have cell (v : Y) : MeasurableSet[MeasurableSpace.comap y inferInstance] (y ⁻¹' {v}) :=
    ⟨{v}, measurableSet_singleton v, rfl⟩
  have cover : (⋃ v, y ⁻¹' {v}) = Set.univ := by ext; simp
  have disj : Pairwise (Function.onFun Disjoint fun v => y ⁻¹' {v}) := fun u v ne =>
    Set.disjoint_left.mpr fun _ a b => ne (a.symm.trans b)
  rw [choiceValue_eq sub, ← setLIntegral_univ, ← cover,
    lintegral_iUnion (fun v => sub _ (cell v)) disj]
  refine tsum_congr fun v => ?_
  rcases (y ⁻¹' {v}).eq_empty_or_nonempty with e | ⟨w₀, h₀⟩
  · simp [e]
  -- On one value of the feedback, each conditional mean is constant.
  have const (h : H) (w) (hw : w ∈ y ⁻¹' {v}) :
      (P⁻[gain h|MeasurableSpace.comap y inferInstance]) w =
        (P⁻[gain h|MeasurableSpace.comap y inferInstance]) w₀ :=
    (measurable_condLExp _ P (gain h)).factorsThrough (show y w = y w₀ from hw.trans h₀.symm)
  rw [setLIntegral_congr_fun (sub _ (cell v))
    (g := fun _ => ⨆ h, (P⁻[gain h|MeasurableSpace.comap y inferInstance]) w₀)
    fun w hw => by simp only [const _ w hw], setLIntegral_const, ENNReal.iSup_mul]
  refine iSup_congr fun h => ?_
  rw [← setLIntegral_const, ← setLIntegral_congr_fun (sub _ (cell v)) (const h),
    setLIntegral_condLExp sub P _ (cell v)]

/-- **The risk of one choice.** In each world take the claim most likely to be
wrong given the feedback, then average. -/
theorem selectionRisk_eq [Nonempty H] [IsFiniteMeasure P] (sub : F ≤ m)
    (hb : ∀ h, MeasurableSet (bad h)) :
    selectionRisk P F bad = ∫⁻ w, ⨆ h, (P⁻[(bad h).indicator 1|F]) w ∂P := by
  rw [selectionRisk_eq_choiceValue sub hb, choiceValue_eq sub]

/-- With no information, the risk is the greatest error of a fixed claim. -/
theorem selectionRisk_bot [Nonempty H] [IsProbabilityMeasure P]
    (hb : ∀ h, MeasurableSet (bad h)) : selectionRisk P ⊥ bad = ⨆ h, P (bad h) := by
  rw [selectionRisk_eq_choiceValue bot_le hb, choiceValue_bot]
  simp only [fun h => lintegral_indicator_one (μ := P) (hb h)]

/-- If all errors are visible, the risk is the chance that some claim is wrong. -/
theorem selectionRisk_visible [Nonempty H] [IsFiniteMeasure P] (sub : F ≤ m)
    (hb : ∀ h, MeasurableSet[F] (bad h)) : selectionRisk P F bad = P (⋃ h, bad h) := by
  have seen (h : H) : Measurable[F] ((bad h).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_const.indicator (hb h)
  rw [selectionRisk_eq_choiceValue sub fun h => sub _ (hb h), choiceValue_visible sub seen,
    ← lintegral_indicator_one (.iUnion fun h => sub _ (hb h))]
  exact lintegral_congr fun w => (Set.indicator_iUnion_apply rfl _ _ _).symm

/-- Feedback with countably many values. -/
theorem selectionRisk_table [Nonempty H] [IsFiniteMeasure P] {Y : Type*} [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] {y : Ω → Y} (hy : Measurable y)
    (hb : ∀ h, MeasurableSet (bad h)) :
    selectionRisk P (MeasurableSpace.comap y inferInstance) bad =
      ∑' v, ⨆ h, P (bad h ∩ y ⁻¹' {v}) := by
  rw [selectionRisk_eq_choiceValue hy.comap_le hb, choiceValue_table hy]
  refine tsum_congr fun v => iSup_congr fun h => ?_
  rw [lintegral_indicator_one (hb h), Measure.restrict_apply (hb h)]

end Exact
end Lakatos.Selection
