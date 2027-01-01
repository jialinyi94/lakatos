import Lakatos.Mechanisms.Thresholdout.Privacy
import Lakatos.Privacy.Generalization

/- The answers of Thresholdout are close to the population means, as long as few
guesses were far from them (Dwork, Feldman, Hardt, Pitassi, Reingold, Roth 2015,
Theorem 25). -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory ProbabilityTheory ResearchGame
open scoped ENNReal

variable {n : ℕ} {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] (φ : Q × X → ℝ)
  (guess : Q → ℝ) (μ : Measure X)

/-- The population mean of a query. -/
noncomputable def population (q : Q) : ℝ := ∫ x, φ (q, x) ∂μ

/-- Independent rows from `μ`, and the noise. -/
noncomputable def law (n : ℕ) (σ : ℝ) : Measure (World n X) :=
  (Measure.pi fun _ => μ).prod (coins σ)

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
variable {φ guess} {σ τ : ℝ}

theorem isProbabilityMeasure_coins (hσ : 0 < σ) : IsProbabilityMeasure (coins σ) := by
  have := isProbabilityMeasure_noise hσ
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  unfold coins
  infer_instance

/-- The joint law of the table and the record. -/
theorem law_record (hσ : 0 < σ) [IsProbabilityMeasure μ] (T : ℝ) (B : ℕ) (hφ : Measurable φ)
    (hg : Measurable guess) (A : Analyst Q Answer) (t : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ⊗ₘ record T B hφ hg A σ t =
      (law μ n σ).map fun w => (w.1, view (game T B hφ hg) A t w) := by
  have := isProbabilityMeasure_coins hσ
  have hv := view_measurable (game (n := n) T B hφ hg) A t
  have : IsMarkovKernel (record (n := n) T B hφ hg A σ t) := Kernel.IsMarkovKernel.map _ hv
  have hw : Measurable fun w : World n X => (w.1, view (game T B hφ hg) A t w) :=
    measurable_fst.prodMk hv
  ext E hE
  rw [Measure.compProd_apply hE, Measure.map_apply hw hE, law, Measure.prod_apply (hw hE)]
  refine lintegral_congr fun s => ?_
  rw [record_apply T B hφ hg A hσ t s (measurable_prodMk_left hE),
    ← lintegral_indicator_one (measurable_prodMk_left (hw hE))]
  rfl

/-- The noise for `m` queries is small, except with chance `(3 m + 1) exp (-τ / (48 σ))`. -/
theorem quiet_le (hσ : 0 < σ) (hτ : 0 < τ) [IsProbabilityMeasure μ] (m : ℕ) :
    (law μ n σ).real {w | ¬ Quiet τ m w} ≤ (3 * m + 1) * Real.exp (-τ / (48 * σ)) := by
  have := isProbabilityMeasure_coins hσ
  have := isProbabilityMeasure_noise hσ
  have := isProbabilityMeasure_laplace hσ
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  have := isProbabilityMeasure_laplace (show 0 < 4 * σ by positivity)
  have : IsProbabilityMeasure (law μ n σ) := by unfold law; infer_instance
  set P := law μ n σ
  set p := Real.exp (-τ / (48 * σ))
  have tail {f : World n X → ℝ} {c t : ℝ} (hf : MeasurePreserving f P (laplace c)) (hc : 0 < c)
      (ht : 0 ≤ t) (e : -t / c = -τ / (48 * σ)) : P.real {w | t ≤ |f w|} ≤ p := by
    have hS : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const measurable_norm
    rw [show {w | t ≤ |f w|} = f ⁻¹' {x | t ≤ |x|} from rfl, measureReal_def,
      hf.measure_preimage hS.nullMeasurableSet, laplace_tail hc ht, e,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have c : MeasurePreserving (fun w : World n X => w.2) P (coins σ) := measurePreserving_snd
  have first : MeasurePreserving (fun w : World n X => w.2.1) P (laplace (2 * σ)) :=
    measurePreserving_fst.comp c
  have each (j : ℕ) : MeasurePreserving (fun w : World n X => w.2.2 j) P (noise σ) :=
    (measurePreserving_eval_infinitePi (fun _ => noise σ) j).comp (measurePreserving_snd.comp c)
  have rest (j : ℕ) : MeasurePreserving (fun w : World n X => (w.2.2 j).2) P
      ((laplace σ).prod (laplace (2 * σ))) := measurePreserving_snd.comp (each j)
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
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The noise scale of the theorem. -/
noncomputable def scale (τ β : ℝ) (m : ℕ) : ℝ := τ / (96 * Real.log (4 * m / β))

/-- **From one query to all answers.** Suppose each of the `m` chosen queries has
a mean over the table within `τ/8` of its population mean, except with chance
`β / (2 m)`. Then, except with chance `β`, every query is answered within `τ` of its
population mean until `B` guesses have missed by more than `τ/2`. -/
theorem accurate_of_means {β : ℝ} {m B : ℕ} (hτ : 0 < τ) (hβ : 0 < β) (hβ' : β ≤ 1) (hm : 0 < m)
    [IsProbabilityMeasure μ] (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer)
    (means : ∀ i < m, (law μ n (scale τ β m)).real {w | τ / 8 ≤
      |mean φ w.1 (action (game (3*τ/4) B hφ hg) A i w) -
        population φ μ (action (game (3*τ/4) B hφ hg) A i w)|} ≤ β / (2 * m)) :
    (law μ n (scale τ β m)).real {w | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
      ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ≤ β := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < Real.log (4 * m / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hσ : 0 < scale τ β m := by unfold scale; positivity
  have := isProbabilityMeasure_coins hσ
  have : IsProbabilityMeasure (law μ n (scale τ β m)) := by unfold law; infer_instance
  set σ := scale τ β m
  set P := law μ n σ
  have quiet := quiet_le (n := n) μ hσ hτ m
  have e : Real.exp (-τ / (48 * σ)) = (β / (4 * m)) ^ 2 := by
    rw [show -τ / (48 * σ) = (2 : ℕ) * -Real.log (4 * m / β) by
      simp only [σ, scale]; push_cast; field_simp; norm_num, Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log (by positivity), inv_div]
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
    _ ≤ (3 * m + 1) * (β / (4 * m)) ^ 2 + ∑ i ∈ Finset.range m, β / (2 * m) := by
        rw [← e]
        exact add_le_add quiet ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun i hi => means i (Finset.mem_range.mp hi)))
    _ ≤ β / 2 + β / 2 := by
        refine add_le_add ?_ (le_of_eq ?_)
        · rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_le_mul_of_nonneg_left hβ' hβ.le, mul_pos hβ (show (0:ℝ) < m by linarith),
            mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ m by linarith), sq_nonneg (m : ℝ),
            mul_le_mul_of_nonneg_left hm' hβ.le]
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ = β := add_halves β

/-- A private record gives close means. -/
theorem means_of_private {a b : ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hσ : 0 < σ) [IsProbabilityMeasure μ]
    {T : ℝ} {B : ℕ} (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer) (i : ℕ)
    (h : Private (record (n := n) T B hφ hg A σ i) a (ENNReal.ofReal δ)) (φ_nn : ∀ p, 0 ≤ φ p)
    (φ_le : ∀ p, φ p ≤ 1) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (size : 16 * Real.log (4 / b) ≤ n * a ^ 2)
    (small : 4 * Real.log (4 / b) / a * δ ≤ b / 4) :
    (law μ n σ).real {w | a ≤ |mean φ w.1 (action (game T B hφ hg) A i w) -
      population φ μ (action (game T B hφ hg) A i w)|} ≤ b := by
  have := isProbabilityMeasure_coins hσ
  have hv := view_measurable (game (n := n) T B hφ hg) A i
  have : IsMarkovKernel (record (n := n) T B hφ hg A σ i) := Kernel.IsMarkovKernel.map _ hv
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
  rw [law_record μ hσ, map_measureReal_apply (measurable_fst.prodMk hv) hS] at main
  exact main

/-- **Theorem 25, first condition.** If `n ≥ 2 B / (σ (τ/8))`, then except with chance
`β` every query is answered within `τ` of its population mean, until `B` guesses
have missed by more than `τ/2`. -/
theorem accurate {β : ℝ} {m B : ℕ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hm : 0 < m) (hB : 0 < B) [IsProbabilityMeasure μ] (hφ : Measurable φ)
    (hg : Measurable guess) (A : Analyst Q Answer) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (size : 2 * B / (scale τ β m * (τ / 8)) ≤ n) :
    (law μ n (scale τ β m)).real {w | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
      ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
        |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ≤ β := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hL : 0 < Real.log (4 * m / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hσ : 0 < scale τ β m := by unfold scale; positivity
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) size
  refine accurate_of_means μ hτ hβ hβ' hm hφ hg A fun i _ =>
    means_of_private μ le_rfl hσ hφ hg A i ?_ φ_nn φ_le (by positivity) (by linarith)
      (by positivity) ?_ ?_ (by rw [mul_zero]; positivity)
  · rw [ENNReal.ofReal_zero]
    refine (record_private (3*τ/4) B hφ hg A hσ φ_nn φ_le i).mono ?_ le_rfl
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
      have e : 2 * B / (scale τ β m * (τ / 8)) * (τ / 8) ^ 2 = 24 * Real.log (4 * m / β) * B := by
        unfold scale; field_simp; norm_num
      rw [← e]; gcongr
    rw [h4]
    linarith [mul_le_mul_of_nonneg_left hB' hL.le]

end Chance
end Lakatos.Mechanisms.Thresholdout
