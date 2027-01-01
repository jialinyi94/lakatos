import Lakatos.Selection
import Mathlib.Probability.Independence.Basic

/- How much a signal reveals about data, and what this does to the risk of a
choice. The data are given by a σ-algebra `D`. Worlds may also hold noise. -/
namespace Lakatos.Leakage
open MeasureTheory ProbabilityTheory Selection
open scoped ENNReal

variable {Ω Y Z U H : Type*}

/-- The greatest conditional chance of `E` given an event about the data. Events of
probability zero contribute zero. -/
noncomputable def peak {m : MeasurableSpace Ω} (P : Measure Ω) (D : MeasurableSpace Ω) (E : Set Ω) : ℝ≥0∞ :=
  ⨆ B, ⨆ (_ : MeasurableSet[D] B), P (B ∩ E) / P B

/-- The leakage factor of the signal `y` about the data: for each value of the
signal, its greatest chance given any event about the data, added over all
values. It is 1 if the signal is independent of the data. Its logarithm to base
2 is the maximal leakage in bits. -/
noncomputable def leakage {m : MeasurableSpace Ω} (P : Measure Ω) (D : MeasurableSpace Ω) (y : Ω → Y) : ℝ≥0∞ :=
  ∑' v, peak P D (y ⁻¹' {v})

variable {D : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {y : Ω → Y}

theorem inter_le_peak [IsFiniteMeasure P] {B : Set Ω} (hB : MeasurableSet[D] B) :
    P (B ∩ E) ≤ peak P D E * P B := by
  by_cases h : P B = 0
  · simp [measure_mono_null Set.inter_subset_left h]
  have : P (B ∩ E) / P B ≤ peak P D E := le_iSup₂_of_le B hB le_rfl
  rwa [ENNReal.div_le_iff h (measure_ne_top _ _)] at this

theorem peak_le [IsFiniteMeasure P] {c : ℝ≥0∞}
    (h : ∀ B, MeasurableSet[D] B → P (B ∩ E) ≤ c * P B) : peak P D E ≤ c := by
  refine iSup₂_le fun B hB => ?_
  by_cases h0 : P B = 0
  · simp [measure_mono_null Set.inter_subset_left h0]
  rw [ENNReal.div_le_iff h0 (measure_ne_top _ _)]
  exact h B hB

theorem peak_eq_zero [IsFiniteMeasure P] (h : P E = 0) : peak P D E = 0 :=
  le_antisymm (peak_le fun _ _ =>
    (measure_mono_null Set.inter_subset_right h).le.trans bot_le) bot_le

theorem peak_le_one [IsFiniteMeasure P] : peak P D E ≤ 1 :=
  peak_le fun _ _ => by rw [one_mul]; exact measure_mono Set.inter_subset_left

/-- A signal that takes values in `S` has leakage at most the size of `S`. -/
theorem leakage_le_card [IsFiniteMeasure P] (S : Finset Y)
    (reach : ∀ v ∉ S, P (y ⁻¹' {v}) = 0) : leakage P D y ≤ S.card := by
  rw [leakage, tsum_eq_sum fun v hv => peak_eq_zero (reach v hv)]
  exact (Finset.sum_le_sum fun v _ => peak_le_one).trans (by simp)

/-- A signal that is a function of the data leaks one unit for each value that
can occur. -/
theorem leakage_visible [IsFiniteMeasure P]
    (hy : ∀ v, MeasurableSet[D] (y ⁻¹' {v})) :
    leakage P D y = ∑' v, if P (y ⁻¹' {v}) = 0 then 0 else 1 := by
  refine tsum_congr fun v => ?_
  split_ifs with h
  · exact peak_eq_zero h
  · refine le_antisymm (peak_le_one) (le_iSup₂_of_le _ (hy v) ?_)
    rw [Set.inter_self, ENNReal.div_self h (measure_ne_top _ _)]

section Countable
variable [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

private theorem total (hy : Measurable y) : ∑' v, P (y ⁻¹' {v}) = P Set.univ := by
  rw [← measure_iUnion (fun u v ne => Set.disjoint_left.mpr fun _ a b => ne (a.symm.trans b))
    fun v => hy (measurableSet_singleton v)]
  congr 1; ext; simp

/-- The leakage factor is never below 1. -/
theorem one_le_leakage [IsProbabilityMeasure P] (hy : Measurable y) : 1 ≤ leakage P D y := by
  rw [← measure_univ (μ := P), ← total hy]
  exact ENNReal.tsum_le_tsum fun v =>
    le_iSup₂_of_le Set.univ (@MeasurableSet.univ _ D) (by simp)

/-- A signal independent of the data leaks nothing. -/
theorem leakage_indep [IsProbabilityMeasure P] (hy : Measurable y)
    (ind : Indep D (MeasurableSpace.comap y inferInstance) P) : leakage P D y = 1 := by
  refine le_antisymm ?_ (one_le_leakage hy)
  rw [← measure_univ (μ := P), ← total hy]
  refine ENNReal.tsum_le_tsum fun v => peak_le fun B hB => ?_
  rw [(Indep_iff _ _ _).mp ind B _ hB ⟨{v}, measurableSet_singleton v, rfl⟩, mul_comm]

/-- **Processing a signal does not add leakage.** The processing may use noise
`u`, as long as the noise is independent of the data and the signal together. -/
theorem leakage_process [MeasurableSpace U] [Countable Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [IsProbabilityMeasure P]
    {u : Ω → U} (hu : Measurable u) {f : Y → U → Z} (hf : ∀ v, Measurable (f v))
    (ind : Indep (D ⊔ MeasurableSpace.comap y inferInstance)
      (MeasurableSpace.comap u inferInstance) P) :
    leakage P D (fun w => f (y w) (u w)) ≤ leakage P D y := by
  let q (v : Y) (z : Z) := P ((fun w => f v (u w)) ⁻¹' {z})
  have row (v : Y) : ∑' z, q v z = 1 := by
    exact (total ((hf v).comp hu)).trans measure_univ
  have one (z : Z) : peak P D ((fun w => f (y w) (u w)) ⁻¹' {z}) ≤
      ∑' v, peak P D (y ⁻¹' {v}) * q v z := by
    refine peak_le fun B hB => ?_
    have cut : B ∩ (fun w => f (y w) (u w)) ⁻¹' {z} ⊆
        ⋃ v, (B ∩ y ⁻¹' {v}) ∩ (fun w => f v (u w)) ⁻¹' {z} := by
      rintro w ⟨hw, hz⟩
      exact Set.mem_iUnion.mpr ⟨y w, ⟨hw, rfl⟩, hz⟩
    refine (measure_mono cut).trans ((measure_iUnion_le _).trans ?_)
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun v => ?_
    have known : MeasurableSet[D ⊔ MeasurableSpace.comap y inferInstance] (B ∩ y ⁻¹' {v}) :=
      MeasurableSet.inter (le_sup_left (a := D) _ hB)
        (le_sup_right (a := D) _ ⟨{v}, measurableSet_singleton v, rfl⟩)
    have split : P ((B ∩ y ⁻¹' {v}) ∩ (fun w => f v (u w)) ⁻¹' {z}) = P (B ∩ y ⁻¹' {v}) * q v z :=
      (Indep_iff _ _ _).mp ind _ _ known ⟨f v ⁻¹' {z}, hf v (measurableSet_singleton z), rfl⟩
    rw [split, mul_right_comm]
    gcongr
    exact inter_le_peak hB
  unfold leakage
  calc _ ≤ ∑' z, ∑' v, peak P D (y ⁻¹' {v}) * q v z := ENNReal.tsum_le_tsum one
    _ = ∑' v, peak P D (y ⁻¹' {v}) * ∑' z, q v z := by
        rw [ENNReal.tsum_comm]; simp only [ENNReal.tsum_mul_left]
    _ = ∑' v, peak P D (y ⁻¹' {v}) := by simp only [row, mul_one]

/-- **From leakage to risk.** Suppose every fixed claim is wrong with chance at
most `β`, and whether it is wrong depends on the data only. Then one claim chosen
from the signal is wrong with chance at most the leakage times `β`. -/
theorem selectionRisk_le_leakage [MeasurableSpace H] [Countable H] [Nonempty H]
    [MeasurableSingletonClass H] [IsProbabilityMeasure P] (sub : D ≤ m) (hy : Measurable y)
    {bad : H → Set Ω} (hb : ∀ h, MeasurableSet[D] (bad h)) {β : ℝ≥0∞} (fixed : ∀ h, P (bad h) ≤ β) :
    selectionRisk P (MeasurableSpace.comap y inferInstance) bad ≤ min 1 (leakage P D y * β) := by
  refine le_min (selectionRisk_le_union.trans prob_le_one) ?_
  rw [selectionRisk_table hy fun h => sub _ (hb h), leakage, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun v => iSup_le fun h =>
    (inter_le_peak (hb h)).trans (by gcongr; exact fixed h)

/-- **Finite output bound.** If the signal takes values in `S`, the risk is at
most the size of `S` times `β`. Errors may depend on anything in the world. -/
theorem selectionRisk_le_card [MeasurableSpace H] [Countable H] [Nonempty H]
    [MeasurableSingletonClass H] [IsProbabilityMeasure P] (hy : Measurable y) (S : Finset Y)
    (reach : ∀ v ∉ S, P (y ⁻¹' {v}) = 0)
    {bad : H → Set Ω} (hb : ∀ h, MeasurableSet (bad h)) {β : ℝ≥0∞} (fixed : ∀ h, P (bad h) ≤ β) :
    selectionRisk P (MeasurableSpace.comap y inferInstance) bad ≤ min 1 (S.card * β) :=
  (selectionRisk_le_leakage le_rfl hy hb fixed).trans
    (min_le_min_left _ (by gcongr; exact leakage_le_card S reach))

end Countable
end Lakatos.Leakage
