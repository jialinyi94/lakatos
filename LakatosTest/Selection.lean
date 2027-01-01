import Lakatos.Selection
import Lakatos.Sequential.Evidence
import Mathlib.MeasureTheory.Function.FactorsThrough

/- What the definitions in `Lakatos.Selection` mean, and the difference between
one report and several. -/
namespace LakatosTest.Selection
open Lakatos ResearchGame Lakatos.Selection MeasureTheory
open scoped ENNReal

variable {Ω H Q Y : Type*} [m : MeasurableSpace Ω] [MeasurableSpace H] [Countable H]
  [MeasurableSpace Q] [MeasurableSpace Y] {P : Measure Ω}

/-- Choosing with the information of an analyst is the same as choosing by a
measurable rule from the signals that analyst has seen. -/
theorem from_view [Nonempty H] [MeasurableSingletonClass H] (G : ResearchGame Ω Q Y)
    (A : Analyst Q Y) (n : ℕ) (bad : H → Set Ω) :
    selectionRisk P (G.info A n) bad =
      ⨆ c : (Fin (n+1) → Y) → H, ⨆ (_ : Measurable c), P {w | w ∈ bad (c (G.view A n w))} := by
  apply le_antisymm
  · refine iSup₂_le fun c hc => ?_
    have h : Measurable[MeasurableSpace.comap (G.view A n) inferInstance] c := hc
    obtain ⟨d, hd, rfl⟩ := h.exists_eq_measurable_comp
    exact le_iSup₂_of_le d hd le_rfl
  · exact iSup₂_le fun c hc => le_iSup₂_of_le (c ∘ G.view A n)
      (hc.comp (G.view_self_adapted A n)) le_rfl

/-- **Exploring a finished data set.** Each claim has a test that collects
evidence along its own timeline `F h`. This need not be the order in which the
analyst looks at the data, and the game may show everything at once. Each action
names a claim. If the initial weights of the tests add up to at most `α`, the
chance of ever naming a false claim whose test succeeds is at most `α`. -/
theorem archive (G : ResearchGame Ω H Y) (wrong : Set H) (F : H → Filtration ℕ m)
    (M : H → ℕ → Ω → ℝ≥0∞) (ad : ∀ h ∈ wrong, ∀ n, Measurable[F h n] (M h n))
    (step : ∀ h ∈ wrong, ∀ n B, MeasurableSet[F h n] B →
      ∫⁻ w in B, M h (n+1) w ∂P ≤ ∫⁻ w in B, M h n w ∂P)
    (b : H → ℝ≥0∞) (init : ∀ h ∈ wrong, ∫⁻ w, M h 0 w ∂P ≤ b h)
    {α : ℝ≥0∞} (total : ∑' h, b h ≤ α) (A : Analyst H Y) :
    P {w | ∃ t, G.action A t w ∈ wrong ∧ ∃ n, 1 ≤ M (G.action A t w) n w} ≤ α := by
  have fixed (h : H) : P {w | h ∈ wrong ∧ ∃ n, 1 ≤ M h n w} ≤ b h := by
    by_cases hh : h ∈ wrong
    · simpa [hh] using (Sequential.ville (ad h hh) (step h hh)).trans (init h hh)
    · simp [hh]
  refine (measure_mono ?_).trans
    (any_report b fixed total fun w => Set.range fun t => G.action A t w)
  rintro w ⟨t, h⟩
  exact ⟨_, ⟨t, rfl⟩, h⟩

/- ## One report or two

Claim 0 is wrong in world 0 and claim 1 in world 1, out of 32 equally likely
worlds. Nothing is shown. -/

def err (h : Fin 2) : Set (Fin 32) := {h.castLE (by decide)}

variable {U : Measure (Fin 32)} (fair : ∀ w, U {w} = 1/32)
include fair

/-- Either claim alone is wrong with chance 1/32. -/
theorem one_report (h : Fin 2) : U (err h) = 1/32 := fair _

/-- Reporting both is wrong with chance 2/32, although nothing was shown. Limits
on feedback help only if the number of reports is limited too. -/
theorem two_reports : U {w | ∃ h ∈ (Set.univ : Set (Fin 2)), w ∈ err h} = 2/32 := by
  have e : {w | ∃ h ∈ (Set.univ : Set (Fin 2)), w ∈ err h} = {0} ∪ {1} := by
    ext w
    simp [err, Fin.exists_fin_two, or_comm]
  rw [e, measure_union (by simp) (measurableSet_singleton _), fair, fair, ← ENNReal.add_div]
  norm_num

end LakatosTest.Selection
