import Mathlib.Probability.ProductMeasure

/- Independent draws: drawing one of them again does not change their joint law. -/
namespace Lakatos
open MeasureTheory Function
open scoped ENNReal

variable {ι X : Type*} [DecidableEq ι] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem redraw (i : ι) : MeasurePreserving (fun p : (ι → X) × X => update p.1 i p.2)
    ((Measure.infinitePi fun _ => μ).prod μ) (Measure.infinitePi fun _ => μ) := by
  refine ⟨measurable_update', Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hs : MeasurableSet (Set.pi (s : Set ι) t) := .pi s.countable_toSet fun j _ => ht j
  rw [Measure.map_apply measurable_update' hs]
  by_cases hi : i ∈ s
  · have : (fun p : (ι → X) × X => update p.1 i p.2) ⁻¹' Set.pi (s : Set ι) t =
        Set.pi (s.erase i : Finset ι) t ×ˢ t i := by
      ext ⟨x, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun h => ⟨fun j hj => by simpa [hj.1] using h j hj.2, by simpa using h i hi⟩,
        fun h j hj => ?_⟩
      by_cases e : j = i
      · subst e; simpa using h.2
      · simpa [e] using h.1 j ⟨e, hj⟩
    rw [this, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ => ht j,
      Finset.prod_erase_mul _ _ hi]
  · have : (fun p : (ι → X) × X => update p.1 i p.2) ⁻¹' Set.pi (s : Set ι) t =
        Set.pi (s : Set ι) t ×ˢ Set.univ := by
      ext ⟨x, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ,
        and_true]
      exact forall₂_congr fun j hj => by rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [this, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ => ht j, measure_univ, mul_one]

/-- The same for integrals. -/
theorem lintegral_redraw (i : ι) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, ∫⁻ a, F (update s i a) ∂μ ∂Measure.infinitePi (fun _ => μ) =
      ∫⁻ s, F s ∂Measure.infinitePi fun _ => μ := by
  rw [← (redraw μ i).lintegral_comp hF]
  exact (lintegral_prod _ (hF.comp measurable_update').aemeasurable).symm

end Lakatos
