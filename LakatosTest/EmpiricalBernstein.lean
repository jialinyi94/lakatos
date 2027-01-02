import Lakatos.Sequential.EmpiricalBernstein

/- The band on fixed records, good and bad predictions, and a prediction made
too late. -/
namespace LakatosTest.EmpiricalBernstein
open Lakatos.Sequential EmpiricalBernstein

/-- A hundred observations alternate between 0 and 1. The record pairs each with
the prediction `p` of it. -/
def alternating (p : ℕ → ℚ) : Fin 100 → ℚ × ℚ := fun i => (p i, if i.val % 2 = 0 then 0 else 1)

/-- Right predictions leave only the cost of the error budget. -/
theorem good : band (1/2) 4 (alternating fun i => if i % 2 = 0 then 0 else 1) =
    (21/50, 29/50) := by decide +kernel

/-- Predicting one half every time costs width. The centre does not move. -/
theorem plain : band (1/2) 4 (alternating fun _ => 1/2) = (17/100, 83/100) := by decide +kernel

/-- **The prediction must come before the observation.** Copy the predictions from
100 fair coin flips. The band is then the mean plus and minus 1/25, whatever the
flips, and it misses 1/2 when the heads are more than 4 away from 50. That has
chance above 1/3. The bound for honest predictions is `2 exp(-3)`, below 1/10. -/
theorem late : (∀ x : Fin 100 → ℚ, band (3/4) 3 (fun i => (x i, x i)) =
      ((∑ i, x i) / 100 - 1/25, (∑ i, x i) / 100 + 1/25)) ∧
    (1/3 : ℚ) < (∑ i ∈ Finset.range 101 with i < 46 ∨ 54 < i, (Nat.choose 100 i : ℚ)) / 2^100 := by
  refine ⟨fun x => ?_, by decide +kernel⟩
  simp only [band, radius, sub_self]
  norm_num

end LakatosTest.EmpiricalBernstein
