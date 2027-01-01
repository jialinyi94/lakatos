import Lakatos.Leakage.MaxInformation
import LakatosTest.Feedback
import LakatosTest.RandomizedResponse

/- What the two numbers of approximate max-information do and do not say. -/
namespace LakatosTest.MaxInformation
open Lakatos Leakage Selection Mechanisms MeasureTheory ProbabilityTheory
open scoped ENNReal

section Error
open Feedback
variable {P : Measure World} [IsProbabilityMeasure P] (fair : ∀ w, P {w} = 1/32)
include fair

/-- **The additive error counts.** The parity of the outcome has factor 1 with
error 1/2. The risk of a claim chosen from it is 2/32, more than 1 times 1/32. -/
theorem error_counts : MaxInfo P id even 1 (1/2) ∧
    1 * (1/32) < selectionRisk P (shown even) err := by
  constructor
  · intro R hR
    have half (v : Bool) : P (even ⁻¹' {v}) = 1/2 := by
      rw [show even ⁻¹' {v} = ((Finset.univ.filter fun w => even w = v : Finset World) : Set World)
        by ext; simp, ← sum_measure_singleton]
      simp only [fair, Finset.sum_const, nsmul_eq_mul]
      rw [show (Finset.univ.filter fun w : World => even w = v).card = 16 by cases v <;> decide,
        ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num
    have he : Measurable even := measurable_of_finite _
    rw [Measure.map_id, Measure.prod_apply_symm hR, lintegral_fintype, Fintype.sum_bool, one_mul]
    simp only [Measure.map_apply he (measurableSet_singleton _), half]
    have all : P ((fun w => (id w, even w)) ⁻¹' R) ≤
        P ((fun w => (w, true)) ⁻¹' R) + P ((fun w => (w, false)) ⁻¹' R) := by
      refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
      cases h : even w
      · exact .inr (by simpa [h] using hw)
      · exact .inl (by simpa [h] using hw)
    calc P ((fun w => (id w, even w)) ⁻¹' R)
        = P ((fun w => (id w, even w)) ⁻¹' R) * (1/2) +
            P ((fun w => (id w, even w)) ⁻¹' R) * (1/2) := by
          rw [← mul_add, ENNReal.add_halves, mul_one]
      _ ≤ (P ((fun w => (w, true)) ⁻¹' R) + P ((fun w => (w, false)) ⁻¹' R)) * (1/2) +
            1 * (1/2) := by gcongr; exact prob_le_one
      _ = _ := by rw [add_mul, one_mul]
  · rw [risk_even fair, one_mul, ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num

end Error

section Law

/-- **The bound is for one law of the data.** Under a law that puts all weight on
one value, showing the data has factor 1 and no error. Under a fair coin it does
not. -/
theorem one_law : MaxInfo (Measure.dirac true) id id 1 0 ∧
    ¬ MaxInfo (RandomizedResponse.coin (1/2) (1/2)) id id 1 0 := by
  constructor
  · intro R hR
    have hd : Measurable fun w : Bool => (id w, id w) := measurable_of_finite _
    rw [← Measure.map_apply hd hR, Measure.map_dirac' hd, Measure.map_id, Measure.dirac_prod_dirac,
      one_mul, add_zero]
    rfl
  · intro h
    have := h.risk_le measurable_id measurable_id (R := {a | a.1 = a.2})
      (Set.toFinite _).measurableSet (β := 1/2) fun v => by cases v <;> simp [RandomizedResponse.coin]
    rw [show {w : Bool | (id w, id w) ∈ {a : Bool × Bool | a.1 = a.2}} = Set.univ by ext; simp,
      measure_univ] at this
    simp at this

/-- **Bounds on single signals do not combine.** The coin and the encrypted
secret each have factor 1 and no error. The pair does not. -/
theorem pair_needs_history :
    MaxInfo RandomizedResponse.pad Prod.fst Prod.snd 1 0 ∧
    MaxInfo RandomizedResponse.pad Prod.fst (fun w => respond w.1 w.2) 1 0 ∧
    ¬ MaxInfo RandomizedResponse.pad Prod.fst (fun w => (w.2, respond w.1 w.2)) 1 0 := by
  have hr : Measurable fun w : Bool × Bool => respond w.1 w.2 := measurable_of_finite _
  refine ⟨maxInfo_indep measurable_fst measurable_snd RandomizedResponse.pad_indep,
    maxInfo_indep measurable_fst hr ?_, fun h => ?_⟩
  · have turn (a : Bool) (t : Set Bool) : RandomizedResponse.coin (1/2) (1/2) (respond a ⁻¹' t) =
        RandomizedResponse.coin (1/2) (1/2) t := by
      have move (b : Bool) : Measure.dirac b (respond a ⁻¹' t) = Measure.dirac (respond a b) t := by
        rw [← Measure.map_dirac' (measurable_of_finite (respond a)),
          Measure.map_apply (measurable_of_finite _) (Set.toFinite t).measurableSet]
      cases a <;> simp only [RandomizedResponse.coin, Measure.add_apply, Measure.smul_apply, move,
        respond] <;> simp [add_comm]
    have cell (s t : Set Bool) : RandomizedResponse.pad
        (Prod.fst ⁻¹' s ∩ (fun w => respond w.1 w.2) ⁻¹' t) =
        RandomizedResponse.coin (1/2) (1/2) s * RandomizedResponse.coin (1/2) (1/2) t := by
      rw [RandomizedResponse.pad, Measure.prod_apply (Set.toFinite _).measurableSet, mul_comm,
        ← lintegral_indicator_const (Set.toFinite s).measurableSet]
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ s
      · rw [Set.indicator_of_mem ha]
        refine Eq.trans ?_ (turn a t)
        congr 1; ext; simp [ha]
      · rw [Set.indicator_of_notMem ha,
          show Prod.mk a ⁻¹' (Prod.fst ⁻¹' s ∩ _) = ∅ by ext; simp [ha]]
        simp
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ _ => ?_
    have h1 := cell s Set.univ
    have h2 := cell Set.univ t
    simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter, measure_univ, mul_one,
      one_mul] at h1 h2
    rw [cell, h1, h2]
  · have := h.risk_le measurable_fst (measurable_snd.prodMk hr)
      (R := {a | a.1 = respond a.2.2 a.2.1}) (Set.toFinite _).measurableSet (β := 1/2)
      fun v => (RandomizedResponse.pad_fst (respond v.2 v.1)).le
    have all : {w : Bool × Bool | w.1 = respond (respond w.1 w.2) w.2} = Set.univ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [respond]
    rw [show {w : Bool × Bool | (w.1, (w.2, respond w.1 w.2)) ∈
      {a : Bool × (Bool × Bool) | a.1 = respond a.2.2 a.2.1}} = Set.univ from all,
      measure_univ] at this
    simp at this

end Law
end LakatosTest.MaxInformation
