import Lakatos.Comparison
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Kernel.Composition.CompMap

/- Differential privacy for mechanisms that read a table of rows. -/
namespace Lakatos
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {ι X Y Z : Type*} [DecidableEq ι] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- Replacing any single row changes the chance of every event by at most the
factor `exp ε`, plus `δ`. Pure privacy is the case `δ = 0`. The relation is
symmetric, since the old row can be put back. -/
def Private (K : Kernel (ι → X) Y) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ (s : ι → X) (i : ι) (a : X) (E : Set Y), MeasurableSet E →
    K s E ≤ ENNReal.ofReal (Real.exp ε) * K (Function.update s i a) E + δ

namespace Private
variable {K : Kernel (ι → X) Y} {ε : ℝ} {δ : ℝ≥0∞}

/-- The inequality read in the other direction. -/
theorem symm (h : Private K ε δ) (s : ι → X) (i : ι) (a : X) {E : Set Y} (hE : MeasurableSet E) :
    K (Function.update s i a) E ≤ ENNReal.ofReal (Real.exp ε) * K s E + δ := by
  simpa using h (Function.update s i a) i (s i) E hE

/-- The bound for functions with values in [0,1]. -/
theorem lintegral_le (h : Private K ε δ) (s : ι → X) (i : ι) (a : X) {f : Y → ℝ≥0∞}
    (hf : Measurable f) (le_one : ∀ y, f y ≤ 1) :
    ∫⁻ y, f y ∂K s ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ y, f y ∂K (Function.update s i a) + δ :=
  lintegral_le_of_events (h s i a) hf le_one

/-- **Processing.** The result depends on the released output only, and may use
fresh randomness. It cannot use hidden randomness of `K`. -/
theorem process (h : Private K ε δ) (N : Kernel Y Z) [IsMarkovKernel N] :
    Private (N ∘ₖ K) ε δ := fun s i a E hE => by
  rw [Kernel.comp_apply' _ _ _ hE, Kernel.comp_apply' _ _ _ hE]
  exact h.lintegral_le s i a (Kernel.measurable_coe N hE) fun _ => prob_le_one

theorem map (h : Private K ε δ) {f : Y → Z} (hf : Measurable f) : Private (K.map f) ε δ :=
  fun s i a E hE => by
    rw [Kernel.map_apply' _ hf _ hE, Kernel.map_apply' _ hf _ hE]
    exact h s i a _ (hf hE)

theorem mono (h : Private K ε δ) {ε' : ℝ} {δ' : ℝ≥0∞} (he : ε ≤ ε') (hd : δ ≤ δ') :
    Private K ε' δ' := fun s i a E hE => (h s i a E hE).trans (by gcongr)

end Private
end Lakatos
