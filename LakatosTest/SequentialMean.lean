import Lakatos.Mechanisms.SequentialMean
import LakatosTest.Fresh

/- Is the mean of a score from 0 to 1 above a quarter? The evidence on a fixed
record, the bound for independent scores, and a stake placed too late. -/
namespace LakatosTest.SequentialMean
open Lakatos Mechanisms.SequentialMean Sequential MeasureTheory ProbabilityTheory
open scoped ENNReal

def zero : Fraction := ⟨0, by norm_num⟩
def one : Fraction := ⟨1, by norm_num⟩
def half : Fraction := ⟨1/2, by norm_num⟩
def third : Fraction := ⟨1/3, by norm_num⟩

/-- Stake everything on a score of 1/2, a third on 1, then half on 0. -/
def recorded : Fin 4 → ℚ := (rule (1/4)).along ((), ![(one, half), (third, one), (half, zero)])

theorem replies : recorded = ![1, 2, 4, 2] := by decide +kernel

-- The same check by running the rule instead of proving the equation.
#guard recorded = ![1, 2, 4, 2]

/-- **Independent scores.** If their mean is at most a quarter, evidence 20 is
ever reached with chance at most 1/20, however the analyst stakes and stops. -/
theorem independent (ν : Measure Fraction) [IsProbabilityMeasure ν]
    (low : ∫ x, (x.val : ℝ) ∂ν ≤ 1/4) (A : Analyst Fraction ℚ) :
    Measure.infinitePi (fun _ : ℕ => ν) {w | ∃ n, 1 ≤ 1/20 *
      (game (1/4) (fun n (w : ℕ → Fraction) => w n) measurable_pi_apply).signal A n w} ≤ 1/20 := by
  have := crosses_le (c := 1/4) Fresh.past (by norm_num) Fresh.draw_measurable
    (P := Measure.infinitePi fun _ : ℕ => ν) (fun n => ?_) A (1/20)
  · refine this.trans_eq ?_
    rw [show (((1/20 : ℚ)) : ℝ) = 1/20 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  · filter_upwards [Fresh.condExp_draw ν (f := fun x : Fraction => (x.val : ℝ))
      (measurable_of_countable _) n] with w hw
    refine hw.trans_le ?_
    simpa using low

/-- **The stake must come before the observation.** Scores 0 and 1 are equally
likely, so the mean is one half. Staking everything on a one and nothing on a
zero, after seeing which it is, gives evidence with mean 3/2 and not 1. -/
theorem late_stake : (growth (1/2) zero zero + growth (1/2) one one) / 2 = 3/2 ∧
    ∀ b, (growth (1/2) b zero + growth (1/2) b one) / 2 = 1 := by
  refine ⟨by decide +kernel, fun b => ?_⟩
  simp only [growth, zero, one]; ring

end LakatosTest.SequentialMean
