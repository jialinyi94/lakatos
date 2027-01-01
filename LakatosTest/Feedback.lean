import Lakatos.Selection

/- Two kinds of feedback, each one fair bit, on 32 equally likely worlds. Claim 0
is wrong in world 0 and claim 1 in world 1. One bit says which half the world is
in, the other whether it is even. Only the second tells the two errors apart. -/
namespace LakatosTest.Feedback
open Lakatos.Selection MeasureTheory
open scoped ENNReal

abbrev World := Fin 32

def err (h : Bool) : Set World := if h then {1} else {0}
def half (w : World) : Bool := w.val < 16
def even (w : World) : Bool := w.val % 2 = 0

/-- The information in a signal. -/
abbrev shown (y : World → Bool) : MeasurableSpace World := MeasurableSpace.comap y inferInstance

theorem both_fair : (Finset.univ.filter fun w => half w).card = 16 ∧
    (Finset.univ.filter fun w => even w).card = 16 := by decide

theorem err_measurable (h : Bool) : MeasurableSet (err h) := (Set.to_countable _).measurableSet

variable {P : Measure World} [IsProbabilityMeasure P] (fair : ∀ w, P {w} = 1/32)
include fair

theorem risk_none : selectionRisk P ⊥ err = 1/32 := by
  rw [selectionRisk_bot err_measurable]
  simp [err, fair, iSup_bool_eq]

omit [IsProbabilityMeasure P] in
theorem cell (y : World → Bool) (h v : Bool) :
    P (err h ∩ y ⁻¹' {v}) = if y (if h then 1 else 0) = v then 1/32 else 0 := by
  cases h <;> simp only [err, if_true, if_false, Bool.false_eq_true] <;> split_ifs with e
  all_goals first
    | rw [Set.inter_eq_left.mpr (by simpa using e), fair]
    | rw [Set.singleton_inter_eq_empty.mpr (by simpa using e), measure_empty]

/-- The half leaves the risk at 1/32, as if nothing were shown. -/
theorem risk_half : selectionRisk P (shown half) err = 1/32 := by
  rw [selectionRisk_table (measurable_of_finite _) err_measurable]
  simp [cell fair, half, iSup_bool_eq]

/-- The parity doubles it. -/
theorem risk_even : selectionRisk P (shown even) err = 2/32 := by
  rw [selectionRisk_table (measurable_of_finite _) err_measurable]
  simp only [cell fair, even, iSup_bool_eq, tsum_fintype, Fintype.sum_bool]
  simp [← two_mul, div_eq_mul_inv]

/-- Picking one claim for all signals and then averaging would miss this: the best
fixed claim is wrong with chance 1/32, a claim that depends on the parity with
chance 2/32. -/
theorem choosing_matters : selectionRisk P ⊥ err < selectionRisk P (shown even) err := by
  rw [risk_none fair, risk_even fair, ← ENNReal.toReal_lt_toReal] <;>
    norm_num [ENNReal.div_eq_top]

/-- So with a 5% limit one fair bit is allowed and the other is not. -/
theorem limit : selectionRisk P (shown half) err ≤ 1/20 ∧
    ¬ selectionRisk P (shown even) err ≤ 1/20 := by
  rw [risk_half fair, risk_even fair]
  constructor
  · exact ENNReal.div_le_div_left (by norm_num) _
  · rw [not_le, ← ENNReal.toReal_lt_toReal] <;> norm_num [ENNReal.div_eq_top]

/-- The same feedback also has a benefit. Gain one for naming the parity: it is
worth one half if the half is shown, and one if the parity is shown. -/
def right (guess : Bool) : Set World := {w | even w = guess}

theorem worth : choiceValue P (shown half) (fun g => (right g).indicator 1) = 1/2 ∧
    choiceValue P (shown even) (fun g => (right g).indicator 1) = 1 := by
  have size (s : Finset World) : P s = s.card * (1/32) := by
    rw [← sum_measure_singleton]; simp [fair]
  have cells (y : World → Bool) (g v : Bool) : ∫⁻ w in y ⁻¹' {v}, (right g).indicator 1 w ∂P =
      (Finset.univ.filter fun w => even w = g ∧ y w = v).card * (1/32) := by
    rw [lintegral_indicator_one (Set.to_countable _).measurableSet,
      Measure.restrict_apply (Set.to_countable _).measurableSet, ← size]
    congr 1; ext w; simp [right]
  constructor <;> rw [choiceValue_table (measurable_of_finite _)] <;>
    simp only [cells, iSup_bool_eq, tsum_fintype, Fintype.sum_bool]
  · rw [show (Finset.univ.filter fun w => even w = true ∧ half w = true).card = 8 by decide,
      show (Finset.univ.filter fun w => even w = false ∧ half w = true).card = 8 by decide,
      show (Finset.univ.filter fun w => even w = true ∧ half w = false).card = 8 by decide,
      show (Finset.univ.filter fun w => even w = false ∧ half w = false).card = 8 by decide]
    rw [max_self, ← ENNReal.toReal_eq_toReal_iff'] <;> norm_num [ENNReal.toReal_add, ENNReal.mul_eq_top]
  · rw [show (Finset.univ.filter fun w => even w = true ∧ even w = true).card = 16 by decide,
      show (Finset.univ.filter fun w => even w = false ∧ even w = true).card = 0 by decide,
      show (Finset.univ.filter fun w => even w = true ∧ even w = false).card = 0 by decide,
      show (Finset.univ.filter fun w => even w = false ∧ even w = false).card = 16 by decide]
    simp only [Nat.cast_zero, zero_mul, zero_le, sup_of_le_left, sup_of_le_right]
    rw [← ENNReal.toReal_eq_toReal_iff'] <;> norm_num [ENNReal.toReal_add, ENNReal.mul_eq_top]

end LakatosTest.Feedback
