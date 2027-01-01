import Lakatos.Selection.Disclosure

/- The best feedback on 32 equally likely worlds. The task is to tell whether the world
is odd. Claim `false` is wrong in world 0 and claim `true` in world 1. -/
namespace LakatosTest.Disclosure
open Lakatos.Selection MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev World := Fin 32

def odd (w : World) : Bool := w.val % 2 = 1

/-- The worlds where some claim is wrong. -/
def risky : Set World := {0, 1}

theorem odd_measurable : Measurable odd := measurable_of_finite _
theorem risky_measurable : MeasurableSet risky := (Set.to_countable _).measurableSet

/-- Claim `h` is wrong in one world. -/
theorem wrong (h : Bool) : risky ∩ odd ⁻¹' {h} = {if h then 1 else 0} := by
  ext w; revert w h; simp only [risky, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_preimage]; decide

variable {P : Measure World} [IsProbabilityMeasure P] (fair : ∀ w, P {w} = 1/32)
include fair

omit [IsProbabilityMeasure P] in
theorem risky_chance : P risky = 1/16 := by
  rw [risky, Set.insert_eq, measure_union (by simp) (measurableSet_singleton _), fair, fair,
    ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
  norm_num [ENNReal.toReal_add, ENNReal.div_eq_top]

omit [IsProbabilityMeasure P] in
theorem even_split (h : Bool) : P (risky ∩ odd ⁻¹' {h}) = P risky / 2 := by
  rw [wrong, fair, risky_chance fair, ← ENNReal.toReal_eq_toReal_iff' (by simp)
    (by simp [ENNReal.div_eq_top])]
  norm_num

/-- **With a 5% risk limit the best feedback is worth 79/80 = 98.75%.** It tells the truth
with chance 4/5 in worlds 0 and 1, and always elsewhere. -/
theorem five_percent :
    (∀ {Y : Type} [MeasurableSpace Y] (K : Kernel World Y) [IsMarkovKernel K],
      risk P odd risky K ≤ 1/20 → worth P odd K ≤ 79/80) ∧
    IsMarkovKernel (disclose odd_measurable risky_measurable (4/5)) ∧
    risk P odd risky (disclose odd_measurable risky_measurable (4/5)) = 1/20 ∧
    worth P odd (disclose odd_measurable risky_measurable (4/5)) = 79/80 := by
  have pr := risky_chance fair
  have rest : P riskyᶜ + 1/20 = 79/80 := by
    rw [prob_compl_eq_one_sub risky_measurable, pr,
      ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp [ENNReal.div_eq_top]),
      ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_sub_of_le (by simp) (by simp)]
    norm_num
  have share : (1/20 : ℝ≥0∞) / P risky = 4/5 := by
    rw [pr, ← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.div_eq_top])
      (by simp [ENNReal.div_eq_top])]
    norm_num
  have low : P risky / 2 ≤ 1/20 := by
    rw [pr, ← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (by simp)]
    norm_num
  have high : 1/20 ≤ P risky := by
    rw [pr, ← ENNReal.toReal_le_toReal (by simp) (by simp)]
    norm_num
  have best {Y : Type} [MeasurableSpace Y] := best_disclosure (Y := Y) odd_measurable
    risky_measurable (even_split fair) low high (by rw [pr]; simp)
  rw [rest, share] at best
  exact ⟨fun K _ h => best.1 K h, (best (Y := Unit)).2⟩

/-- With a 3% limit no mechanism qualifies, even one that reveals nothing. One claim must be
chosen, and a fixed claim already has risk 1/32. -/
theorem three_percent {Y : Type*} [MeasurableSpace Y] (K : Kernel World Y) [IsMarkovKernel K] :
    ¬ risk P odd risky K ≤ 3/100 :=
  no_mechanism odd_measurable risky_measurable (even_split fair) (by
    rw [risky_chance fair, ← ENNReal.toReal_lt_toReal (by simp [ENNReal.div_eq_top])
      (by simp [ENNReal.div_eq_top])]
    norm_num) K

end LakatosTest.Disclosure
