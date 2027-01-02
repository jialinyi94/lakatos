import LakatosTest.Fractions
import Lakatos.Mechanisms.BernoulliTesting
import LakatosTest.Fresh

/- Is a coin heads more than half the time? The evidence on a fixed record, the
bound for independent flips, and a repeated flip for which it fails. -/
namespace LakatosTest.BernoulliTesting
open Lakatos Mechanisms.BernoulliTesting MeasureTheory ProbabilityTheory
open scoped ENNReal

def all : Fraction := ⟨1, by norm_num⟩
open LakatosTest.Fractions

/-- Stake half, then all, then half. Heads, heads, tails. -/
def recorded : Fin 4 → ℚ :=
  (rule (1/2)).along ((), ![(half, true), (all, true), (half, false)])

theorem replies : recorded = ![1, 3/2, 3, 3/2] := by decide +kernel

-- The same check by running the rule instead of proving the equation.
#guard recorded = ![1, 3/2, 3, 3/2]

/-- Five heads with everything staked multiply the evidence by 32. -/
theorem five_heads : (rule (1/2)).along (n := 5) ((), fun _ => (all, true)) (Fin.last 5) = 32 := by
  decide +kernel

/-- A zero null chance is a boundary case. Evidence never grows, even on heads. -/
theorem zero_chance : (rule 0).along (n := 1) ((), fun _ => (half, true)) (Fin.last 1) = 1/2 := by
  decide +kernel

/-- **Independent flips.** If heads has chance at most one half, evidence 20 is
ever reached with chance at most 1/20, however the analyst stakes and stops. -/
theorem independent (ν : Measure Bool) [IsProbabilityMeasure ν] (fair : ν.real {true} ≤ 1/2)
    (A : Analyst Fraction ℚ) :
    Measure.infinitePi (fun _ : ℕ => ν) {w | ∃ n, 1 ≤ 1/20 *
      (game (1/2) (fun n (w : ℕ → Bool) => w n) measurable_pi_apply).signal A n w} ≤ 1/20 := by
  have := crosses_le (c := 1/2) Fresh.past (by norm_num) Fresh.draw_measurable
    (P := Measure.infinitePi fun _ : ℕ => ν) (fun n => ?_) A (1/20)
  · refine this.trans_eq ?_
    rw [show (((1/20 : ℚ)) : ℝ) = 1/20 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  · have h := Fresh.condExp_draw ν (f := ({true} : Set Bool).indicator fun _ => 1)
      (measurable_of_finite _) n
    filter_upwards [h] with w hw
    refine hw.trans_le ?_
    rw [integral_indicator_const _ (measurableSet_singleton _)]
    simpa using fair

def stake_all : Analyst Fraction ℚ := fun _ => ⟨fun _ => all, measurable_const⟩

/-- **Each round fair, but not given the past.** One fair flip is shown again in
every round. Evidence 20 is then reached with chance at least one half. -/
theorem repeated (P : Measure Bool) (fair : P {true} = 1/2) :
    1/2 ≤ P {w | ∃ n, 1 ≤ 1/20 *
      (game (1/2) (fun _ (w : Bool) => w) fun _ => measurable_id).signal stake_all n w} := by
  rw [← fair]
  refine measure_mono ?_
  rintro w rfl
  refine ⟨5, ?_⟩
  decide +kernel

end LakatosTest.BernoulliTesting
