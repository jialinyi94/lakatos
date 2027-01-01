import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/- What the proofs need to know about noise: the cost of a shift, and the tails. -/
namespace Lakatos
open MeasureTheory
open scoped ENNReal NNReal

/-- `L b` is a law of noise with scale `b`. Adding a number `c` from `G` to the noise
costs at most the factor `exp (|c| / b)`. -/
structure Shifts (G : AddSubgroup ℝ) (L : ℝ → Measure ℝ) : Prop where
  prob {b : ℝ} : 0 < b → IsProbabilityMeasure (L b)
  cost {b : ℝ} : 0 < b → ∀ c ∈ G, ∀ {f : ℝ → ℝ≥0∞}, Measurable f →
    ∫⁻ x, f (x + c) ∂L b ≤ ENNReal.ofReal (Real.exp (|c| / b)) * ∫⁻ x, f x ∂L b

/-- Noise with scale `b` has size `t` or more with chance at most `K exp (-t / b)`. -/
def Tails (K : ℝ≥0) (L : ℝ → Measure ℝ) : Prop :=
  ∀ {b : ℝ}, 0 < b → ∀ {t : ℝ}, 0 ≤ t → L b {x | t ≤ |x|} ≤ K * ENNReal.ofReal (Real.exp (-t / b))

/-- The cost of a shift, for events. If `S` shifted by `c` lies in `S'`, then `S` is at most
the factor `exp (|c| / b)` more likely than `S'`. -/
theorem Shifts.event {G : AddSubgroup ℝ} {L : ℝ → Measure ℝ} (noise : Shifts G L) {b c : ℝ}
    (hb : 0 < b) (hc : c ∈ G) {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (sub : ∀ x ∈ S, x + c ∈ S') :
    L b S ≤ ENNReal.ofReal (Real.exp (|c| / b)) * L b S' := by
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS']
  refine (lintegral_mono fun x => ?_).trans (noise.cost hb c hc (measurable_one.indicator hS'))
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (sub x h)]; rfl
  · rw [Set.indicator_of_notMem h]; exact zero_le

end Lakatos
