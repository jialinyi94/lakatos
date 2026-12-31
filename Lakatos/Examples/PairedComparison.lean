import Lakatos.Methods.PairedComparison

/- The paired comparison bound at two sample sizes. -/
namespace Lakatos.Examples.PairedComparison
open Methods

-- 9/256 is within 5%. Choosing afterwards gives 18/256, which is not.
theorem eightTasks : safe (paired 8 7) ∧ tail 8 7 = 9 ∧ ¬ 20 * (2 * tail 8 7) ≤ 2 ^ 8 :=
  ⟨paired_safe (by decide) (by decide), by decide, by decide⟩

-- The threshold check does not enumerate the 2 ^ 100 histories.
theorem hundredTasks : safe (paired 100 59) := paired_safe (by decide) (by decide +kernel)

#print axioms eightTasks
#print axioms hundredTasks
end Lakatos.Examples.PairedComparison
