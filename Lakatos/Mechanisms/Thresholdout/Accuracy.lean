import Lakatos.Mechanisms.Thresholdout.ApproximatePrivacy
import Lakatos.Privacy.Generalization
import Mathlib.Analysis.Complex.ExponentialBounds

/- The answers of Thresholdout are close to the population means, as long as few
guesses were far from them (Dwork, Feldman, Hardt, Pitassi, Reingold, Roth 2015,
Theorem 25). -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory ProbabilityTheory ResearchGame
open scoped ENNReal NNReal

variable {n : ℕ} {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] (φ : Q × X → ℝ)
  (guess : Q → ℝ) (μ : Measure X)

/-- Independent rows from `μ`, and the noise. -/
noncomputable def law (L : ℝ → Measure ℝ) (μ : Measure X) (n : ℕ) (σ : ℝ) :
    Measure (World n X) := (Measure.pi fun _ => μ).prod (coins L σ)

section Path
variable {φ guess} {T : ℝ} {B : ℕ} (hφ : Measurable φ) (hg : Measurable guess)
  (A : Analyst Q Answer)

/-- The number of queries before `t` whose guess was more than `τ/2` away from the
population mean. -/
noncomputable def misses (τ : ℝ) (B t : ℕ) (w : World n X) : ℕ :=
  ∑ j ∈ Finset.range t, if τ / 2 < |population φ μ (action (game (3*τ/4) B hφ hg) A j w) -
    guess (action (game (3*τ/4) B hφ hg) A j w)| then 1 else 0

/-- All noise for the first `m` queries is small. -/
def Quiet (τ : ℝ) (m : ℕ) (w : World n X) : Prop :=
  |w.2.1| < τ / 24 ∧
  ∀ j < m, |(w.2.2 j).1| < τ / 12 ∧ |(w.2.2 j).2.1| < τ / 48 ∧ |(w.2.2 j).2.2| < τ / 24

variable {τ : ℝ} {m : ℕ} {w : World n X}

/-- While the noise is small and the means over the table are close to the
population means, budget is used only for guesses that missed. -/
theorem budget_left (quiet : Quiet τ m w)
    (near : ∀ j < m, |mean φ w.1 (action (game (3*τ/4) B hφ hg) A j w) -
      population φ μ (action (game (3*τ/4) B hφ hg) A j w)| < τ / 8) {t : ℕ} (ht : t ≤ m) :
    B ≤ (run (3*τ/4) B hφ hg A t w).2.1 + misses μ hφ hg A τ B t w ∧
      |(run (3*τ/4) B hφ hg A t w).2.2| < τ / 24 := by
  induction t with
  | zero => exact ⟨Nat.le_add_right _ _, quiet.1⟩
  | succ t ih =>
    obtain ⟨left, small⟩ := ih (by omega)
    obtain ⟨h1, h2, h3⟩ := quiet.2 t ht
    have d := near t ht
    rw [run_succ, misses, Finset.sum_range_succ]
    change B ≤ _ + (misses μ hφ hg A τ B t w + _) ∧ _
    set q := action (game (3*τ/4) B hφ hg) A t w
    have hq : (A t).val (run (3*τ/4) B hφ hg A t w).1 = q := rfl
    simp only [next, hq, step]
    split_ifs with empty fires miss miss miss
    all_goals try exact ⟨by simp only; omega, small⟩
    · exact ⟨by simp only; omega, h3⟩
    · exfalso
      have := abs_sub_abs_le_abs_sub (mean φ w.1 q - guess q) (population φ μ q - guess q)
      rw [sub_sub_sub_cancel_right] at this
      linarith [(abs_lt.mp small).1, (abs_lt.mp h1).1]

/-- Under the same conditions every query is answered, and the answer is close to
the population mean, until the misses use up the budget. -/
theorem answer_close (quiet : Quiet τ m w)
    (near : ∀ j < m, |mean φ w.1 (action (game (3*τ/4) B hφ hg) A j w) -
      population φ μ (action (game (3*τ/4) B hφ hg) A j w)| < τ / 8) {i : ℕ} (hi : i < m)
    (few : misses μ hφ hg A τ B (i+1) w < B) :
    ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
      |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ := by
  obtain ⟨left, small⟩ := budget_left μ hφ hg A quiet near hi.le
  obtain ⟨h1, h2, h3⟩ := quiet.2 i hi
  have d := near i hi
  have pos : (run (3*τ/4) B hφ hg A i w).2.1 ≠ 0 := by
    rw [misses, Finset.sum_range_succ] at few
    change misses μ hφ hg A τ B i w + _ < B at few
    omega
  have said : signal (game (3*τ/4) B hφ hg) A (i+1) w =
      (run (3*τ/4) B hφ hg A (i+1) w).1 (Fin.last _) := rfl
  rw [said, run_succ]
  set q := action (game (3*τ/4) B hφ hg) A i w
  have hq : (A i).val (run (3*τ/4) B hφ hg A i w).1 = q := rfl
  simp only [next, hq, step, pos, if_false, Fin.snoc_last]
  rw [abs_lt] at small h1 h2 d
  split_ifs with fires
  · exact ⟨_, rfl, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have := abs_le.mp (not_lt.mp fires)
    exact ⟨_, rfl, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end Path

section Chance
variable {φ guess} {σ τ : ℝ} {M : AddSubgroup ℝ} {L : ℝ → Measure ℝ} (S : Shifts M L)

include S in
theorem isProbabilityMeasure_coins (hσ : 0 < σ) : IsProbabilityMeasure (coins L σ) := by
  have := isProbabilityMeasure_noise S hσ
  have := S.prob (show 0 < 2 * σ by positivity)
  unfold coins
  infer_instance

include S in
/-- The joint law of the table and the record. -/
theorem law_record (hσ : 0 < σ) [IsProbabilityMeasure μ] (T : ℝ) (B : ℕ) (hφ : Measurable φ)
    (hg : Measurable guess) (A : Analyst Q Answer) (t : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ⊗ₘ record T B hφ hg A L σ t =
      (law L μ n σ).map fun w => (w.1, view (game T B hφ hg) A t w) := by
  have := isProbabilityMeasure_coins S hσ
  have hv := view_measurable (game (n := n) T B hφ hg) A t
  have : IsMarkovKernel (record (n := n) T B hφ hg A L σ t) := Kernel.IsMarkovKernel.map _ hv
  have hw : Measurable fun w : World n X => (w.1, view (game T B hφ hg) A t w) :=
    measurable_fst.prodMk hv
  ext E hE
  rw [Measure.compProd_apply hE, Measure.map_apply hw hE, law, Measure.prod_apply (hw hE)]
  refine lintegral_congr fun s => ?_
  rw [record_apply T B hφ hg A S hσ t s (measurable_prodMk_left hE),
    ← lintegral_indicator_one (measurable_prodMk_left (hw hE))]
  rfl

include S in
/-- The noise for `m` queries is small, except with chance `K (3 m + 1) exp (-τ / (48 σ))`.
For Laplace noise `K` is 1. -/
theorem quiet_le {K : ℝ≥0} (tails : Tails K L) (hσ : 0 < σ) (hτ : 0 < τ)
    [IsProbabilityMeasure μ] (m : ℕ) :
    (law L μ n σ).real {w | ¬ Quiet τ m w} ≤ K * (3 * m + 1) * Real.exp (-τ / (48 * σ)) := by
  have := isProbabilityMeasure_coins S hσ
  have := isProbabilityMeasure_noise S hσ
  have := S.prob hσ
  have := S.prob (show 0 < 2 * σ by positivity)
  have := S.prob (show 0 < 4 * σ by positivity)
  have : IsProbabilityMeasure (law L μ n σ) := by unfold law; infer_instance
  set P := law L μ n σ
  set p := K * Real.exp (-τ / (48 * σ)) with hp
  have tail {f : World n X → ℝ} {c t : ℝ} (hf : MeasurePreserving f P (L c)) (hc : 0 < c)
      (ht : 0 ≤ t) (e : -t / c = -τ / (48 * σ)) : P.real {w | t ≤ |f w|} ≤ p := by
    have hS : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const measurable_norm
    rw [show {w | t ≤ |f w|} = f ⁻¹' {x | t ≤ |x|} from rfl, measureReal_def,
      hf.measure_preimage hS.nullMeasurableSet]
    refine (ENNReal.toReal_mono (by finiteness) (tails hc ht)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_pos _).le, e]
  have c : MeasurePreserving (fun w : World n X => w.2) P (coins L σ) := measurePreserving_snd
  have first : MeasurePreserving (fun w : World n X => w.2.1) P (L (2 * σ)) :=
    measurePreserving_fst.comp c
  have each (j : ℕ) : MeasurePreserving (fun w : World n X => w.2.2 j) P (noise L σ) :=
    (measurePreserving_eval_infinitePi (fun _ => noise L σ) j).comp (measurePreserving_snd.comp c)
  have rest (j : ℕ) : MeasurePreserving (fun w : World n X => (w.2.2 j).2) P
      ((L σ).prod (L (2 * σ))) := measurePreserving_snd.comp (each j)
  have sub : {w : World n X | ¬ Quiet τ m w} ⊆ {w | τ / 24 ≤ |w.2.1|} ∪
      ⋃ j ∈ Finset.range m, ({w | τ / 12 ≤ |(w.2.2 j).1|} ∪ ({w | τ / 48 ≤ |(w.2.2 j).2.1|} ∪
        {w | τ / 24 ≤ |(w.2.2 j).2.2|})) := by
    intro w hw
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range, not_or,
      not_exists, not_le] at h
    exact hw ⟨h.1, fun j hj => h.2 j hj⟩
  calc P.real _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ p + ∑ j ∈ Finset.range m, (p + (p + p)) := by
        refine add_le_add (tail first (by positivity) (by positivity) (by field_simp; norm_num))
          ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        refine (measureReal_union_le _ _).trans (add_le_add ?_
          ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)))
        · exact tail (measurePreserving_fst.comp (each j)) (show 0 < 4 * σ by positivity)
            (by positivity) (by field_simp; norm_num)
        · exact tail (measurePreserving_fst.comp (rest j)) hσ (by positivity)
            (by field_simp)
        · exact tail (measurePreserving_snd.comp (rest j)) (show 0 < 2 * σ by positivity)
            (by positivity) (by field_simp; norm_num)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hp]; ring

/-- The largest noise scale of the theorem. -/
noncomputable def scale (τ β : ℝ) (m : ℕ) : ℝ := τ / (96 * Real.log (4 * m / β))

theorem scale_pos {β : ℝ} {m : ℕ} (hτ : 0 < τ) (hβ : 0 < β) (hβ' : β ≤ 1) (hm : 0 < m) :
    0 < scale τ β m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : 0 < Real.log (4 * m / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  unfold scale; positivity

include S in
/-- **From one query to all answers.** Suppose each of the `m` chosen queries has
a mean over the table within `τ/8` of its population mean, except with chance
`β / (2 m)`. Then, except with chance `β`, every query is answered within `τ` of its
population mean until `B` guesses have missed by more than `τ/2`. -/
theorem accurate_of_means {K : ℝ≥0} (tails : Tails K L) (hK : K ≤ 2) {β : ℝ} {m B : ℕ}
    (hσ : 0 < σ) (small : σ ≤ scale τ β m) (hτ : 0 < τ) (hβ : 0 < β) (hβ' : β ≤ 1) (hm : 0 < m)
    [IsProbabilityMeasure μ] (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer)
    (means : ∀ i < m, (law L μ n σ).real {w | τ / 8 ≤
      |mean φ w.1 (action (game (3*τ/4) B hφ hg) A i w) -
        population φ μ (action (game (3*τ/4) B hφ hg) A i w)|} ≤ β / (2 * m)) :
    (law L μ n σ).real {w | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
      ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ≤ β := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < Real.log (4 * m / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have := isProbabilityMeasure_coins S hσ
  have : IsProbabilityMeasure (law L μ n σ) := by unfold law; infer_instance
  set P := law L μ n σ
  have quiet := quiet_le (n := n) μ S tails hσ hτ m
  have e : Real.exp (-τ / (48 * σ)) ≤ (β / (4 * m)) ^ 2 := by
    rw [scale, le_div_iff₀ (by positivity)] at small
    have : -τ / (48 * σ) ≤ (2 : ℕ) * -Real.log (4 * m / β) := by
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    refine (Real.exp_le_exp.mpr this).trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hK' : (K : ℝ) ≤ 2 := by exact_mod_cast hK
  have sub : {w : World n X | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
      ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ⊆
      {w | ¬ Quiet τ m w} ∪ ⋃ i ∈ Finset.range m, {w | τ / 8 ≤
        |mean φ w.1 (action (game (3*τ/4) B hφ hg) A i w) -
          population φ μ (action (game (3*τ/4) B hφ hg) A i w)|} := by
    rintro w ⟨i, hi, few, bad⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range, not_or,
      not_exists, not_le, not_not] at h
    exact bad (answer_close μ hφ hg A h.1 h.2 hi few)
  calc P.real _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * (3 * m + 1) * (β / (4 * m)) ^ 2 + ∑ i ∈ Finset.range m, β / (2 * m) := by
        refine add_le_add (quiet.trans (by gcongr)) ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun i hi => means i (Finset.mem_range.mp hi)))
    _ ≤ β / 2 + β / 2 := by
        refine add_le_add ?_ (le_of_eq ?_)
        · rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_le_mul_of_nonneg_left hβ' hβ.le, mul_pos hβ (show (0:ℝ) < m by linarith),
            mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ m by linarith), sq_nonneg (m : ℝ),
            mul_le_mul_of_nonneg_left hm' hβ.le]
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ = β := add_halves β

include S in
/-- A private record gives close means. -/
theorem means_of_private {a b : ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hσ : 0 < σ) [IsProbabilityMeasure μ]
    {T : ℝ} {B : ℕ} (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer) (i : ℕ)
    (h : Private (record (n := n) T B hφ hg A L σ i) a (ENNReal.ofReal δ)) (φ_nn : ∀ p, 0 ≤ φ p)
    (φ_le : ∀ p, φ p ≤ 1) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (size : 16 * Real.log (4 / b) ≤ n * a ^ 2)
    (small : 4 * Real.log (4 / b) / a * δ ≤ b / 4) :
    (law L μ n σ).real {w | a ≤ |mean φ w.1 (action (game T B hφ hg) A i w) -
      population φ μ (action (game T B hφ hg) A i w)|} ≤ b := by
  have := isProbabilityMeasure_coins S hσ
  have hv := view_measurable (game (n := n) T B hφ hg) A i
  have : IsMarkovKernel (record (n := n) T B hφ hg A L σ i) := Kernel.IsMarkovKernel.map _ hv
  have hq : Measurable fun p : (Fin (i+1) → Answer) × X => φ ((A i).val p.1, p.2) :=
    hφ.comp (((A i).property.comp measurable_fst).prodMk measurable_snd)
  have main := Private.mean_le (μ := μ) hδ h ha ha' hb hb' size small hq (fun _ => φ_nn _)
    fun _ => φ_le _
  have hS : MeasurableSet {p : (Fin n → X) × (Fin (i+1) → Answer) | a ≤
      |(∑ j, φ ((A i).val p.2, p.1 j)) / n - ∫ x, φ ((A i).val p.2, x) ∂μ|} := by
    have h1 := (mean_measurable (n := n) hφ).comp
      (measurable_fst.prodMk ((A i).property.comp measurable_snd))
    have h2 : Measurable fun y => ∫ x, φ ((A i).val y, x) ∂μ :=
      (StronglyMeasurable.integral_prod_right' (ν := μ) hq.stronglyMeasurable).measurable
    exact measurableSet_le measurable_const (h1.sub (h2.comp measurable_snd)).norm
  rw [law_record μ S hσ, map_measureReal_apply (measurable_fst.prodMk hv) hS] at main
  exact main

include S in
/-- **Theorem 25, first condition**, for every law of noise that allows the shifts by `1/n`
and by the change of a mean. If `σ ≤ scale τ β m` and `n ≥ 2 B / (σ (τ/8))`, then except
with chance `β` every query is answered within `τ` of its population mean, until `B`
guesses have missed by more than `τ/2`. -/
theorem accurate_of {K : ℝ≥0} (tails : Tails K L) (hK : K ≤ 2) {β : ℝ} {m B : ℕ} (hσ : 0 < σ)
    (small : σ ≤ scale τ β m) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hm : 0 < m) (hB : 0 < B) [IsProbabilityMeasure μ] (hφ : Measurable φ)
    (hg : Measurable guess) (A : Analyst Q Answer) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (unit : 1 / (n : ℝ) ∈ M) (grid : ∀ (s : Fin n → X) (i : Fin n) (a : X) (q : Q),
      mean φ s q - mean φ (Function.update s i a) q ∈ M)
    (size : 2 * B / (σ * (τ / 8)) ≤ n) :
    (law L μ n σ).real {w | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
      ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ≤ β := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hL : 0 < Real.log (4 * m / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) size
  refine accurate_of_means μ S tails hK hσ small hτ hβ hβ' hm hφ hg A fun i _ =>
    means_of_private μ S le_rfl hσ hφ hg A i ?_ φ_nn φ_le (by positivity) (by linarith)
      (by positivity) ?_ ?_ (by rw [mul_zero]; positivity)
  · rw [ENNReal.ofReal_zero]
    refine (record_private_of (3*τ/4) B hφ hg A S hσ φ_nn φ_le unit grid i).mono ?_ le_rfl
    rw [div_le_iff₀ (by positivity)] at size ⊢
    linarith
  · rw [div_le_one (by positivity)]; linarith
  · have h4 : Real.log (4 / (β / (2 * m))) = Real.log 2 + Real.log (4 * m / β) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
    have h2 : Real.log 2 ≤ Real.log (4 * m / β) / 2 := by
      have : Real.log (2 ^ 2) ≤ Real.log (4 * m / β) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hβ]; linarith)
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h3 : 24 * Real.log (4 * m / β) * B ≤ n * (τ / 8) ^ 2 := by
      have size := (div_le_iff₀ (by positivity)).mp size
      rw [scale, le_div_iff₀ (by positivity)] at small
      linarith [mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ n * (τ / 8) by positivity),
        mul_le_mul_of_nonneg_left size hL.le]
    rw [h4]
    linarith [mul_le_mul_of_nonneg_left hB' hL.le]

/-- **Theorem 25, first condition.** If `n ≥ 2 B / (σ (τ/8))`, then except with chance
`β` every query is answered within `τ` of its population mean, until `B` guesses
have missed by more than `τ/2`. -/
theorem accurate {β : ℝ} {m B : ℕ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hm : 0 < m) (hB : 0 < B) [IsProbabilityMeasure μ] (hφ : Measurable φ)
    (hg : Measurable guess) (A : Analyst Q Answer) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (size : 2 * B / (scale τ β m * (τ / 8)) ≤ n) :
    (law laplace μ n (scale τ β m)).real {w | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
      ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ≤ β :=
  accurate_of μ laplace_shifts laplace_tails (by norm_num) (scale_pos hτ hβ hβ' hm) le_rfl
    hτ hτ' hβ hβ' hm hB hφ hg A φ_nn φ_le
    (AddSubgroup.mem_top _) (fun _ _ _ _ => AddSubgroup.mem_top _) size

/-- With a power of 2 chosen for `a` and `L`, the error term is at most `exp (-3 L)`. -/
private theorem tail_exponent {a L p v : ℝ} (ha : 0 < a) (hl : 0 < L)
    (hp : 1 + 6 * L / a ≤ p) (hp' : p ≤ 2 + 12 * L / a) (la : a ≤ L) (hv : v ≤ a ^ 2 / (1600 * L)) :
    v * (p * (p - 1) / 2) - a * (p - 1) ≤ -3 * L := by
  have hp₁ : 0 ≤ p - 1 := by linarith [show 0 ≤ 6 * L / a by positivity]
  have hpa : 6 * L ≤ (p - 1) * a := (div_le_iff₀ ha).mp (by linarith)
  have he : p * a ≤ 14 * L := by
    linarith [(le_div_iff₀ ha).mp (show p - 2 ≤ 12 * L / a by linarith)]
  have hfa : v * p ≤ a := by
    refine (mul_le_mul_of_nonneg_right hv (show 0 ≤ p by linarith)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1600 * L)]
    linarith [mul_le_mul_of_nonneg_left he ha.le, mul_nonneg ha.le hl.le]
  linarith only [mul_le_mul_of_nonneg_right hfa hp₁, hpa]

/-- **Theorem 25, second condition.** The number of rows grows with the square root of
the budget. With `a = τ/8` and `b = β / (2 m)`, the condition is
`n ≥ 80 √(B log (1 / (a b))) / (a σ)`. -/
theorem accurate_sqrt {β : ℝ} {m B : ℕ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hm : 0 < m) (hB : 0 < B) [IsProbabilityMeasure μ] (hφ : Measurable φ)
    (hg : Measurable guess) (A : Analyst Q Answer) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (size : 80 * √(B * Real.log (1 / (τ / 8 * (β / (2 * m))))) / (τ / 8 * scale τ β m) ≤ n) :
    (law laplace μ n (scale τ β m)).real {w | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
      ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ≤ β := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 < Real.log (4 * m / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hσ : 0 < scale τ β m := by unfold scale; positivity
  set σ := scale τ β m
  set a := τ / 8
  set b := β / (2 * m)
  set L := Real.log (1 / (a * b))
  have ha : 0 < a := by positivity
  have ha' : a ≤ 1 / 8 := by simp only [a]; linarith
  have hb : 0 < b := by positivity
  have hb' : b ≤ 1 / 2 := by
    simp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hab : a * b ≤ 1 / 16 := (mul_le_mul ha' hb' hb.le (by norm_num)).trans_eq (by norm_num)
  have hL : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith [mul_pos ha hb]
  have root : 1 ≤ √(B * L) := Real.one_le_sqrt.mpr (by nlinarith)
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) size
  have size' : 80 * √(B * L) ≤ n * (a * σ) := (div_le_iff₀ (by positivity)).mp size
  have cost : B * (2 / (σ * n)) ^ 2 ≤ a ^ 2 / (1600 * L) := by
    have sq := pow_le_pow_left₀ (by positivity) size' 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at sq
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨j, low, high⟩ := exists_nat_pow_near (x := 1 + 6 * L / a) (y := 2)
    (by linarith [show 0 ≤ 6 * L / a by positivity]) (by norm_num)
  have tail := tail_exponent ha (by linarith) high.le
    (show (2 : ℝ) ^ (j+1) ≤ 2 + 12 * L / a by
      rw [pow_succ]; linarith [show 12 * L / a = 2 * (6 * L / a) by ring]) (by linarith) cost
  have e3 : Real.exp (-3 * L) = (a * b) ^ 3 := by
    rw [show -3 * L = (3 : ℕ) * -L by push_cast; ring, Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log (by positivity), one_div, inv_inv]
  have hH : Real.log (4 / b) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hb (by positivity)]
    nlinarith [mul_pos ha hb]
  have hL' : L ≤ 1 / (a * b) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  refine accurate_of_means μ laplace_shifts laplace_tails (by norm_num) hσ le_rfl
    hτ hβ hβ' hm hφ hg A fun i _ =>
    means_of_private μ laplace_shifts (δ := (a * b) ^ 3) (by positivity) hσ hφ hg A i ?_ φ_nn
      φ_le ha (by linarith) hb (by linarith) ?_ ?_
  · refine (record_private_approx (3*τ/4) B hφ hg A hσ φ_nn φ_le i j a).mono le_rfl ?_
    rw [← e3]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_trans (le_of_eq ?_) tail))
    ring
  · have h4 : Real.log (4 / b) = Real.log 2 + Real.log (4 * m / β) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; simp only [b]; field_simp
    have h2 : Real.log 2 ≤ Real.log (4 * m / β) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hβ]; linarith)
    have h3 : 960 * Real.log (4 * m / β) * √(B * L) ≤ n * a ^ 2 := by
      have e : a = 12 * Real.log (4 * m / β) * σ := by
        simp only [a, σ, scale]; field_simp; norm_num
      calc _ = 80 * √(B * L) * (12 * Real.log (4 * m / β)) := by ring
        _ ≤ n * (a * σ) * (12 * Real.log (4 * m / β)) := by gcongr
        _ = n * (a * (12 * Real.log (4 * m / β) * σ)) := by ring
        _ = _ := by rw [← e]; ring
    rw [h4]
    change _ ≤ n * a ^ 2
    linarith [mul_le_mul_of_nonneg_left root hK.le]
  · calc _ ≤ 4 * (1 / (a * b)) / a * (a * b) ^ 3 := by
          gcongr; exact hH.trans hL'
      _ = 4 * (a * b) * b := by field_simp
      _ ≤ b / 4 := by nlinarith

/-- **Theorem 25.** Either condition on the number of rows is enough. -/
theorem accurate_min {β : ℝ} {m B : ℕ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hm : 0 < m) (hB : 0 < B) [IsProbabilityMeasure μ] (hφ : Measurable φ)
    (hg : Measurable guess) (A : Analyst Q Answer) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (size : min (max (2 * B / (scale τ β m * (τ / 8))) (Real.log (6 / (β / (2 * m))) / (τ / 8) ^ 2))
      (80 * √(B * Real.log (1 / (τ / 8 * (β / (2 * m))))) / (τ / 8 * scale τ β m)) ≤ n) :
    (law laplace μ n (scale τ β m)).real {w | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
      ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ≤ β := by
  rcases min_le_iff.mp size with h | h
  · exact accurate μ hτ hτ' hβ hβ' hm hB hφ hg A φ_nn φ_le ((le_max_left _ _).trans h)
  · exact accurate_sqrt μ hτ hτ' hβ hβ' hm hB hφ hg A φ_nn φ_le h

end Chance
end Lakatos.Mechanisms.Thresholdout
