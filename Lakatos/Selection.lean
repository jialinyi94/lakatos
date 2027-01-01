import Lakatos.Coarsen
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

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
end Lakatos.Selection
