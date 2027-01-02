import Lakatos.Means
import Lakatos.Mechanisms.Holdout

/- An example for the executable holdout. A row is a forecast feature and the
observed rain bit. Threshold q predicts rain exactly when the feature is below q.
The baseline q = 0 always predicts dry. -/
namespace LakatosExamples.Rain

open Lakatos Lakatos.Mechanisms.Holdout MeasureTheory ProbabilityTheory

abbrev Row := ℕ × Bool
abbrev U := Fin 1100 → Row

def hit (q : ℕ) (r : Row) : ℕ :=
  if decide (r.1 < q) = r.2 then 1 else 0

/-- At least 108 more correct answers than the baseline, on the same 1100 rows. -/
def test (q : ℕ) (u : U) : Bool :=
  decide ((∑ i, hit 0 (u i)) + 108 ≤ ∑ i, hit q (u i))

theorem test_measurable : Measurable (fun a : ℕ × U => test a.1 a.2) :=
  measurable_of_countable _

noncomputable def accuracy (μ : Measure Row) (q : ℕ) : ℝ :=
  ∫ r, (hit q r : ℝ) ∂μ

/-- Rescale the difference of the two indicators to the unit interval. -/
private noncomputable def score (p : ℕ × Row) : ℝ :=
  ((hit p.1 p.2 : ℝ) - hit 0 p.2 + 1) / 2

private theorem score_bounds (p : ℕ × Row) : 0 ≤ score p ∧ score p ≤ 1 := by
  unfold score hit
  split_ifs <;> norm_num

private theorem threshold :
    2 * Real.exp (-2 * 1100 * (108 / 2200 : ℝ) ^ 2) ≤ 1 / 100 := by
  have lower : (200 : ℝ) ≤ Real.exp (2 * 1100 * (108 / 2200 : ℝ) ^ 2) := by
    have e := Real.sum_le_exp_of_nonneg (x := 53 / 100) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    calc
      _ ≤ Real.exp (53/100) ^ 10 := (by norm_num : (200:ℝ) ≤ _).trans
        (pow_le_pow_left₀ (by norm_num) e 10)
      _ = Real.exp ((10 : ℕ) * (53/100)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)
  rw [neg_mul, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).2
  rw [one_mul, show (2 : ℝ) * 100 = 200 by norm_num]
  exact lower

variable (μ : Measure Row) [IsProbabilityMeasure μ]

/-- A fixed model whose population accuracy is no better than the baseline
passes on 1100 independent draws from μ with probability at most one percent. -/
theorem test_valid (q : ℕ) (hq : accuracy μ q ≤ accuracy μ 0) :
    (Measure.pi fun _ : Fin 1100 => μ) {u | test q u = true} ≤ 1 / 100 := by
  have hits (j : ℕ) : Integrable (fun r => (hit j r : ℝ)) μ :=
    .of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun r => by unfold hit; split <;> norm_num)
  have low : population score μ q ≤ 1/2 := by
    unfold population score
    rw [integral_div, integral_add ((hits q).sub' (hits 0)) (integrable_const _),
      integral_sub (hits q) (hits 0), integral_const]
    simp only [probReal_univ, one_smul]
    unfold accuracy at hq
    linarith
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)]
  norm_num
  have far := mean_far_le (n := 1100) (φ := score) (measurable_of_countable _)
    (fun p => (score_bounds p).1) (fun p => (score_bounds p).2) μ q
    (ε := 108 / 2200) (by norm_num)
  push_cast at far
  refine le_trans (measureReal_mono ?_) (far.trans threshold)
  intro u pass
  have h : (∑ i, (hit 0 (u i) : ℝ)) + 108 ≤ ∑ i, (hit q (u i) : ℝ) := by
    exact_mod_cast of_decide_eq_true pass
  simp only [Set.mem_setOf_eq]
  refine le_trans ?_ (le_abs_self _)
  simp only [mean, score, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  linarith

/-- Any analyst using independent exploration data may submit five thresholds,
stopping at the first pass. The chance of ever passing a model whose population
accuracy is no better than the baseline is at most five percent. -/
theorem project_valid {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {explore : Ω → X} {hold : Ω → U}
    (hx : Measurable explore) (hu : MeasurePreserving hold P (Measure.pi fun _ => μ))
    (ind : IndepFun explore hold P) (A : Analyst ℕ (X ⊕ Bool)) :
    let G := game 5 1 hx hu.measurable test_measurable
    P {w | ∃ n, G.signal A (n+1) w = .inr true ∧
      accuracy μ (G.action A n w) ≤ accuracy μ 0} ≤ 1 / 20 := by
  refine le_trans (first_le (m := 5) (hx := hx) (hu := hu.measurable) (ht := test_measurable)
    (β := 1/100) A ind (bad := {q | accuracy μ q ≤ accuracy μ 0})
    (Set.to_countable _).measurableSet ?_) ?_
  · intro q hq
    have hs : MeasurableSet {u | test q u = true} := (Set.to_countable _).measurableSet
    exact (hu.measure_preimage hs.nullMeasurableSet).le.trans (test_valid μ q hq)
  · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num

/-- Rain and dry cases in five feature bins. Thresholds 0 through 4 give
770, 812, 857, 877 and 878 correct predictions, respectively. -/
def table (i : Fin 1100) : Row :=
  if i.val < 82 then (0, decide (i.val < 62))
  else if i.val < 187 then (1, decide (i.val < 157))
  else if i.val < 287 then (2, decide (i.val < 247))
  else if i.val < 388 then (3, decide (i.val < 338))
  else (4, decide (i.val < 470))

end LakatosExamples.Rain
