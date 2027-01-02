import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/- A project is allowed to combine different games. What the methods must
share is the law of the whole study and the event the user wants to control.
No particular organization of files, sessions, or agents is part of the proof. -/
namespace Lakatos.Project
open MeasureTheory
open scoped ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {α β γ : ℝ≥0∞} {E A B : Set Ω}

/-- Two guarantees on the same population. No independence between errors
is required. Each guarantee must apply in the actual combined experiment. -/
theorem combine (cover : E ⊆ A ∪ B) (left : P A ≤ α) (right : P B ≤ β)
    (budget : α + β ≤ γ) : P E ≤ γ :=
  (measure_mono cover).trans ((measure_union_le _ _).trans ((add_le_add left right).trans budget))

/-- Countably many adaptive charges. The project error must be covered by
component events. The local inequality is a statistical obligation, not
something that follows from the pathwise budget. Charges may depend on the
path. This form also covers an agent that makes a random number of attempts. -/
theorem valid [Countable I] [IsProbabilityMeasure P] (bad : I → Set Ω)
    (charge : I → Ω → ℝ≥0∞)
    (cover : E ⊆ ⋃ i, bad i)
    (known : ∀ i, Measurable (charge i))
    (localBound : ∀ i, P (bad i) ≤ ∫⁻ w, charge i w ∂P)
    (budget : ∀ w, ∑' i, charge i w ≤ α) :
    P E ≤ α := by
  calc P E ≤ ∑' i, P (bad i) := (measure_mono cover).trans (measure_iUnion_le _)
    _ ≤ ∑' i, ∫⁻ w, charge i w ∂P := ENNReal.tsum_le_tsum localBound
    _ = ∫⁻ w, ∑' i, charge i w ∂P :=
      (lintegral_tsum fun i => (known i).aemeasurable).symm
    _ ≤ ∫⁻ _, α ∂P := lintegral_mono budget
    _ = α := by simp

end Lakatos.Project
