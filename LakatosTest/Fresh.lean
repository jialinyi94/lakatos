import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Filtration

/- Independent draws from one law, one in each round. This is the simplest
setting in which the next observation is fresh given the past. -/
namespace LakatosTest.Fresh
open MeasureTheory ProbabilityTheory

variable {I : Type*} [MeasurableSpace I]

/-- The draws before round n. -/
def past : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → I)) where
  seq n := ⨆ r ∈ Set.Iio n, MeasurableSpace.comap (fun w : ℕ → I => w r) inferInstance
  mono' _ _ h := biSup_mono fun _ hr => lt_of_lt_of_le hr h
  le' _ := iSup₂_le fun r _ => (measurable_pi_apply r).comap_le

/-- Draw k is known by round k + 1. -/
theorem draw_measurable (k : ℕ) : Measurable[past (k+1)] (fun w : ℕ → I => w k) :=
  Measurable.of_comap_le (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Iio (k+1)) =>
    MeasurableSpace.comap (fun w : ℕ → I => w r) inferInstance) k (Nat.lt_succ_self k) le_rfl)

variable (ν : Measure I) [IsProbabilityMeasure ν]

/-- Draw k is independent of the draws before it. -/
theorem draw_indep (k : ℕ) : Indep (past k)
    (MeasurableSpace.comap (fun w : ℕ → I => w k) inferInstance)
    (Measure.infinitePi fun _ : ℕ => ν) := by
  have := indep_iSup_of_disjoint (fun r => (measurable_pi_apply (X := fun _ : ℕ => I) r).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x)
      fun _ => measurable_id)) (S := Set.Iio k) (T := {k}) (by simp)
  rw [iSup_singleton] at this; exact this

/-- Given the past, a function of the next draw has its plain mean. -/
theorem condExp_draw {f : I → ℝ} (hf : Measurable f) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν)[fun w => f (w k) | past k]
      =ᵐ[Measure.infinitePi fun _ : ℕ => ν] fun _ => ∫ x, f x ∂ν := by
  refine (condExp_indep_eq (measurable_pi_apply (X := fun _ : ℕ => I) k).comap_le (past.le k)
    (hf.comp (comap_measurable fun w : ℕ → I => w k)).stronglyMeasurable
    (draw_indep ν k).symm).trans (.of_forall fun _ => ?_)
  have e := integral_map (μ := Measure.infinitePi fun _ : ℕ => ν)
    (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k).map_eq] at e
  exact e.symm

end LakatosTest.Fresh
