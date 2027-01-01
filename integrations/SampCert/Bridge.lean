import Lakatos.Privacy.ByteSampler
import SampCert.Samplers.Bernoulli.Properties
import SampCert.Samplers.Geometric.Properties
import Lean

/- Optional cross-check against the unmodified SampCert sources. Its counter
includes the final failed trial. The local host counts only the successes. -/
namespace Lakatos.ByteSampler
open MeasureTheory
open scoped ENNReal

def trial (c : Byte) (d : ℕ) : SLang Bool :=
  SLang.BernoulliSample (c.val ^ d) ⟨256 ^ d, by positivity⟩
    (Nat.pow_le_pow_left (Nat.le_of_lt c.isLt) d)

/-- Agreement at every possible result, including zero successes. -/
theorem sampcert_count (c : Byte) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    tapes d (count c ⁻¹' {k}) = SLang.probGeometric (trial c d) (k+1) := by
  have hc : ENNReal.ofReal (q c ^ d) =
      (↑(c.val ^ d) : ℝ≥0∞) / ↑((256 : ℕ) ^ d) := by
    rw [q, div_pow, ENNReal.ofReal_div_of_pos (by positivity)]
    simp
  rw [← ofReal_measureReal, count_prob c hd, SLang.probGeometric_apply]
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, trial,
    SLang.BernoulliSample_apply_true, SLang.BernoulliSample_apply_false]
  rw [ENNReal.ofReal_mul (pow_nonneg (pow_nonneg (q_nonneg c) d) k),
    ENNReal.ofReal_pow (pow_nonneg (q_nonneg c) d),
    ENNReal.ofReal_sub _ (pow_nonneg (q_nonneg c) d), ENNReal.ofReal_one, hc]
  rfl

end Lakatos.ByteSampler

open Lean Elab Command in
run_cmd
  for ax in (← liftCoreM (collectAxioms ``Lakatos.ByteSampler.sampcert_count)) do
    unless ax ∈ [``propext, ``Quot.sound, ``Classical.choice] do
      throwError "Unexpected axiom {ax}"
