import Lakatos.Privacy.ByteSampler
import Lakatos.Mechanisms.Thresholdout.Discrete

/- Each draw has its own tape of independent uniform bytes. Two draws
produce a signed count. Blocks of one, four and two bytes give the
comparison, numerical answer and refreshed threshold, respectively. -/
namespace Lakatos.ByteSampler
open MeasureTheory ProbabilityTheory Lakatos.Mechanisms.Thresholdout

variable {d : ℕ} (c : Byte)

noncomputable def chance : unitInterval := ⟨q c, q_nonneg c, (q_lt c).le⟩

abbrev Pair (d : ℕ) := Tape d × Tape d

noncomputable def signed (w : Pair d) : ℤ :=
  difference (count c w.1) (count c w.2)

noncomputable def pairLaw (d : ℕ) := (tapes d).prod (tapes d)

instance : IsProbabilityMeasure (pairLaw d) := by unfold pairLaw; infer_instance

theorem signed_law (hd : 0 < d) :
    MeasurePreserving (signed c) (pairLaw d) (twoSided (chance c ^ d)) := by
  have one : MeasurePreserving (count c) (tapes d) (Lakatos.count (chance c ^ d)) := by
    apply count_law c hd
    simp [chance]
  exact (show MeasurePreserving (fun a : ℕ × ℕ => difference a.1 a.2)
      ((Lakatos.count (chance c ^ d)).prod (Lakatos.count (chance c ^ d)))
      (twoSided (chance c ^ d)) from ⟨measurable_of_countable _, rfl⟩).comp (one.prod one)

abbrev Round := Pair 1 × Pair 4 × Pair 2
abbrev Source := Pair 2 × (ℕ → Round)

noncomputable def roundLaw := (pairLaw 1).prod ((pairLaw 4).prod (pairLaw 2))
instance : IsProbabilityMeasure roundLaw := by unfold roundLaw; infer_instance
noncomputable def sourceLaw := (pairLaw 2).prod (Measure.infinitePi fun _ : ℕ => roundLaw)

noncomputable def roundDraw (w : Round) : ℤ × ℤ × ℤ :=
  (signed c w.1, signed c w.2.1, signed c w.2.2)

noncomputable def drawAll (w : Source) : ℤ × (ℕ → ℤ × ℤ × ℤ) :=
  (signed c w.1, fun i => roundDraw c (w.2 i))

instance : IsProbabilityMeasure sourceLaw := by unfold sourceLaw; infer_instance

/-- The full sequence, including the starting threshold, has the product law
required by the discrete privacy and accuracy theorems. -/
theorem drawAll_law : MeasurePreserving (drawAll c) sourceLaw (allCounts (chance c)) := by
  unfold allCounts counts
  have compare := signed_law c (d := 1) (by decide)
  rw [pow_one] at compare
  have each := compare.prod ((signed_law c (d := 4) (by decide)).prod
    (signed_law c (d := 2) (by decide)))
  have ht := signed_law c (d := 2) (by decide)
  refine ht.prod ⟨measurable_pi_lambda _ fun i => each.measurable.comp (measurable_pi_apply i), ?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℕ => roundLaw)
    (f := fun _ => roundDraw c) (fun _ => each.measurable)).trans
      (congrArg Measure.infinitePi (funext fun _ => each.map_eq))

end Lakatos.ByteSampler
