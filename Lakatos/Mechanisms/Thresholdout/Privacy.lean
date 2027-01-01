import Lakatos.Information
import Lakatos.Mechanisms.Thresholdout

/- The answers of Thresholdout are private. Two runs on tables that differ in one
row are compared query by query, for equal answers so far, and with the hidden
noise of the threshold shifted by the change of a mean. -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory ProbabilityTheory ResearchGame
open scoped ENNReal

private theorem cost_mul (a b : ℝ) : ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) =
    ENNReal.ofReal (Real.exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]

section OneQuery
variable {σ Δ T : ℝ} {H H' : Type*} [MeasurableSpace H] [MeasurableSpace H']

/-- How values after two runs compare, for a table and a neighbor. `h` is what the
analyst has seen. With budget `k+1` left, the second run has the threshold noise
shifted by `Δ`. With no budget left, the noise does not matter. A full unit of
budget costs `2 * Δ / σ`, and a quarter unit is paid when the noise is drawn. -/
def Close (σ Δ : ℝ) (F F' : H × State → ℝ≥0∞) : Prop :=
  (∀ h g g', F (h, 0, g) ≤ F' (h, 0, g')) ∧
  ∀ h k g, F (h, k+1, g) ≤
    ENNReal.ofReal (Real.exp ((k + 3/4) * (2 * Δ / σ))) * F' (h, k+1, g + Δ)

/-- Draw the noise of the threshold. -/
theorem Close.draw (hσ : 0 < σ) (hΔ : 0 ≤ Δ) {F F' : H × State → ℝ≥0∞} (c : Close σ Δ F F')
    (hF' : Measurable F') (h : H) (k : ℕ) :
    ∫⁻ g, F (h, k, g) ∂laplace (2 * σ) ≤
      ENNReal.ofReal (Real.exp (k * (2 * Δ / σ))) * ∫⁻ g, F' (h, k, g) ∂laplace (2 * σ) := by
  cases k with
  | zero => simpa using lintegral_mono fun g => c.1 h g g
  | succ k =>
    have hf : Measurable fun g => F' (h, k+1, g) := by fun_prop
    calc _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp ((k + 3/4) * (2 * Δ / σ))) * F' (h, k+1, g + Δ)
          ∂laplace (2 * σ) := lintegral_mono fun g => c.2 h k g
      _ = ENNReal.ofReal (Real.exp ((k + 3/4) * (2 * Δ / σ))) *
          ∫⁻ g, F' (h, k+1, g + Δ) ∂laplace (2 * σ) := lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (Real.exp ((k + 3/4) * (2 * Δ / σ))) *
          (ENNReal.ofReal (Real.exp (|Δ| / (2 * σ))) *
            ∫⁻ g, F' (h, k+1, g) ∂laplace (2 * σ)) := by
          gcongr
          exact lintegral_laplace_le (by positivity) Δ hf
      _ = _ := by
          rw [← mul_assoc, cost_mul, abs_of_nonneg hΔ]
          congr 3
          push_cast
          field_simp
          ring

/-- One query with budget left, as a sum over the two outcomes of the comparison. -/
theorem lintegral_step (hσ : 0 < σ) {G : State × Answer → ℝ≥0∞} (hG : Measurable G) (k : ℕ)
    (g v b : ℝ) : ∫⁻ w, G (step T (k+1, g) v b w) ∂noise σ =
      (∫⁻ x, ∫⁻ g', G ((k, g'), .inr (v + x)) ∂laplace (2 * σ) ∂laplace σ) *
        laplace (4 * σ) {e | T + g + e < |v - b|} +
      G ((k+1, g), .inr b) * laplace (4 * σ) {e | T + g + e < |v - b|}ᶜ := by
  have := isProbabilityMeasure_laplace hσ
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  have := isProbabilityMeasure_laplace (show 0 < 4 * σ by positivity)
  have hS : MeasurableSet {e | T + g + e < |v - b|} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hs : Measurable fun w : Noise => G (step T (k+1, g) v b w) :=
    hG.comp ((step_measurable T).comp (measurable_const.prodMk
      ((measurable_const (a := (v, b))).prodMk measurable_id)))
  have hin : Measurable fun p : ℝ × ℝ => G ((k, p.2), .inr (v + p.1)) := by fun_prop
  set D := ∫⁻ x, ∫⁻ g', G ((k, g'), .inr (v + x)) ∂laplace (2 * σ) ∂laplace σ
  have inner (e : ℝ) : ∫⁻ p, G (step T (k+1, g) v b (e, p)) ∂(laplace σ).prod (laplace (2 * σ)) =
      {e | T + g + e < |v - b|}.indicator (fun _ => D) e +
      {e | T + g + e < |v - b|}ᶜ.indicator (fun _ => G ((k+1, g), .inr b)) e := by
    by_cases h : T + g + e < |v - b|
    · rw [Set.indicator_of_mem (show e ∈ {e | T + g + e < |v - b|} from h),
        Set.indicator_of_notMem
          (show e ∉ {e | T + g + e < |v - b|}ᶜ from not_not_intro h), add_zero]
      simp only [step, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, h, if_true,
        Nat.add_sub_cancel]
      exact lintegral_prod _ hin.aemeasurable
    · rw [Set.indicator_of_notMem (show e ∉ {e | T + g + e < |v - b|} from h),
        Set.indicator_of_mem (show e ∈ {e | T + g + e < |v - b|}ᶜ from h), zero_add]
      simp [step, h]
  rw [noise, lintegral_prod _ hs.aemeasurable, lintegral_congr inner,
    lintegral_add_left (measurable_const.indicator hS), lintegral_indicator_const hS,
    lintegral_indicator_const hS.compl]

omit [MeasurableSpace H] in
/-- **One query.** The comparison of values carries over one query, if the two
means differ by at most `Δ`. An answer above the threshold costs a quarter unit for
the comparison and half a unit for the number. The next threshold pays the last
quarter. An answer below the threshold is free. -/
theorem Close.step (hσ : 0 < σ) (hΔ : 0 ≤ Δ) {F F' : H' × State → ℝ≥0∞} (c : Close σ Δ F F')
    (hF : Measurable F) (hF' : Measurable F') {add : H → Answer → H'}
    (ha : ∀ h, Measurable (add h)) {v v' b : H → ℝ} (near : ∀ h, |v h - v' h| ≤ Δ) :
    Close σ Δ
      (fun p => ∫⁻ w, F (add p.1 (step T p.2 (v p.1) (b p.1) w).2,
        (step T p.2 (v p.1) (b p.1) w).1) ∂noise σ)
      (fun p => ∫⁻ w, F' (add p.1 (step T p.2 (v' p.1) (b p.1) w).2,
        (step T p.2 (v' p.1) (b p.1) w).1) ∂noise σ) := by
  constructor
  · intro h g g'
    exact lintegral_mono fun w => by simpa [Thresholdout.step] using c.1 _ g g'
  intro h k g
  set u := 2 * Δ / σ
  have hh := ha h
  have hG : Measurable fun p : State × Answer => F (add h p.2, p.1) := by fun_prop
  have hG' : Measurable fun p : State × Answer => F' (add h p.2, p.1) := by fun_prop
  refine (lintegral_step hσ hG k g (v h) (b h)).trans_le (le_of_le_of_eq ?_
    (congrArg _ (lintegral_step hσ hG' k (g + Δ) (v' h) (b h)).symm))
  rw [mul_add]
  have d := near h
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  have hS (x g : ℝ) : MeasurableSet {e | T + g + e < |x - b h|} :=
    measurableSet_lt (by fun_prop) measurable_const
  refine add_le_add ?_ ?_
  · have hI : Measurable fun y : ℝ => ∫⁻ g', F' (add h (.inr y), k, g') ∂laplace (2 * σ) :=
      Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => F' (add h (.inr p.1), k, p.2))
        (by fun_prop)
    have number : ∫⁻ x, ∫⁻ g', F (add h (.inr (v h + x)), k, g') ∂laplace (2 * σ) ∂laplace σ ≤
        ENNReal.ofReal (Real.exp (k * u + u / 2)) *
        ∫⁻ x, ∫⁻ g', F' (add h (.inr (v' h + x)), k, g') ∂laplace (2 * σ) ∂laplace σ := by
      calc _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (k * u)) *
            ∫⁻ g', F' (add h (.inr (v' h + (x + (v h - v' h)))), k, g') ∂laplace (2 * σ)
              ∂laplace σ := lintegral_mono fun x => by
              rw [show v' h + (x + (v h - v' h)) = v h + x by ring]
              exact c.draw hσ hΔ hF' _ k
        _ = ENNReal.ofReal (Real.exp (k * u)) *
            ∫⁻ x, ∫⁻ g', F' (add h (.inr (v' h + (x + (v h - v' h)))), k, g') ∂laplace (2 * σ)
              ∂laplace σ := lintegral_const_mul _ (hI.comp (by fun_prop))
        _ ≤ ENNReal.ofReal (Real.exp (k * u)) * (ENNReal.ofReal (Real.exp (|v h - v' h| / σ)) *
            ∫⁻ x, ∫⁻ g', F' (add h (.inr (v' h + x)), k, g') ∂laplace (2 * σ) ∂laplace σ) := by
              gcongr
              exact lintegral_laplace_le hσ _ (hI.comp (measurable_const.add measurable_id))
        _ ≤ _ := by
              have half : |v h - v' h| / σ ≤ u / 2 := by
                rw [show u / 2 = Δ / σ by simp only [u]; ring]
                gcongr
              rw [← mul_assoc, cost_mul]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.mpr (by linarith))) _
    have fires : laplace (4 * σ) {e | T + g + e < |v h - b h|} ≤
        ENNReal.ofReal (Real.exp (u / 4)) *
          laplace (4 * σ) {e | T + (g + Δ) + e < |v' h - b h|} := by
      refine (laplace_le (show 0 < 4 * σ by positivity) (-(2 * Δ)) (hS _ _)
        (hS (v' h) (g + Δ)) fun e he => ?_).trans (le_of_eq ?_)
      · have := abs_sub_abs_le_abs_sub (v h - b h) (v' h - b h)
        rw [sub_sub_sub_cancel_right] at this
        have he : T + g + e < |v h - b h| := he
        show T + (g + Δ) + (e + -(2 * Δ)) < |v' h - b h|
        linarith
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        congr 3
        simp only [u]
        field_simp
    calc _ ≤ _ := mul_le_mul' number fires
      _ = _ := by
          rw [mul_mul_mul_comm, cost_mul, ← mul_assoc, ← mul_assoc]
          congr 4
          ring
  · have stay : laplace (4 * σ) {e | T + g + e < |v h - b h|}ᶜ ≤
        laplace (4 * σ) {e | T + (g + Δ) + e < |v' h - b h|}ᶜ := by
      refine measure_mono (Set.compl_subset_compl.mpr fun e he => ?_)
      have := abs_sub_abs_le_abs_sub (v' h - b h) (v h - b h)
      rw [sub_sub_sub_cancel_right, abs_sub_comm (v' h) (v h)] at this
      have he : T + (g + Δ) + e < |v' h - b h| := he
      show T + g + e < |v h - b h|
      linarith
    exact (mul_le_mul' (c.2 _ k g) stay).trans_eq (mul_assoc _ _ _)

end OneQuery

section Run
variable {n : ℕ} {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] {φ : Q × X → ℝ}
  {guess : Q → ℝ} (T : ℝ) (B : ℕ) (hφ : Measurable φ) (hg : Measurable guess)
  (A : Analyst Q Answer)

/-- All that matters after `t` queries: the signals, and the hidden state. -/
noncomputable def run (t : ℕ) (w : World n X) : (Fin (t+1) → Answer) × State :=
  (view (game T B hφ hg) A t w, state φ guess T B t (w, fun i => action (game T B hφ hg) A i w))

theorem run_measurable (t : ℕ) : Measurable (run (n := n) T B hφ hg A t) :=
  (view_measurable _ A t).prodMk ((state_measurable T B hφ hg t).comp
    (measurable_id.prodMk (measurable_pi_lambda _ fun i =>
      (A i).property.comp (view_measurable _ A i))))

private theorem snoc_meas {t : ℕ} : Measurable fun a : (Fin (t+1) → Answer) × Answer =>
    (Fin.snoc (α := fun _ => Answer) a.1 a.2 : Fin (t+2) → Answer) := by
  refine measurable_pi_lambda _ (Fin.lastCases ?_ fun i => ?_)
  · simpa using measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst

variable (φ guess) in
/-- What one more query does, given its noise. -/
noncomputable def next (s : Fin n → X) (t : ℕ) (p : (Fin (t+1) → Answer) × State) (w : Noise) :
    (Fin (t+2) → Answer) × State :=
  let r := step T p.2 (mean φ s ((A t).val p.1)) (guess ((A t).val p.1)) w
  (Fin.snoc (α := fun _ => Answer) p.1 r.2, r.1)

theorem run_succ (t : ℕ) (w : World n X) :
    run T B hφ hg A (t+1) w = next φ guess T A w.1 t (run T B hφ hg A t w) (w.2.2 t) := by
  have h : choices A (view (game T B hφ hg) A t w) =
      fun i : Fin (t+1) => action (game T B hφ hg) A i w := funext (choices_eq_action _ A t w)
  simp only [run, view, h]
  rfl

include hφ hg in
theorem next_measurable (s : Fin n → X) (t : ℕ) : Measurable fun a : ((Fin (t+1) → Answer) × State)
    × Noise => next φ guess T A s t a.1 a.2 := by
  have hq : Measurable fun a : ((Fin (t+1) → Answer) × State) × Noise => (A t).val a.1.1 :=
    (A t).property.comp (by fun_prop)
  have hr := (step_measurable T).comp ((measurable_snd.comp measurable_fst).prodMk
    ((((mean_measurable hφ).comp ((measurable_const (a := s)).prodMk hq)).prodMk
      (hg.comp hq)).prodMk measurable_snd))
  exact (snoc_meas.comp ((measurable_fst.comp measurable_fst).prodMk hr.snd)).prodMk hr.fst

/-- The noise of later queries does not matter. -/
theorem run_update {t j : ℕ} (hj : t ≤ j) (s : Fin n → X) (g : ℝ) (ν : ℕ → Noise) (w : Noise) :
    run T B hφ hg A t (s, g, Function.update ν j w) = run T B hφ hg A t (s, g, ν) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, run_succ, ih (by omega)]
    simp only [Function.update_of_ne (show t ≠ j by omega)]

theorem isProbabilityMeasure_noise {σ : ℝ} (hσ : 0 < σ) : IsProbabilityMeasure (noise σ) := by
  have := isProbabilityMeasure_laplace hσ
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  have := isProbabilityMeasure_laplace (show 0 < 4 * σ by positivity)
  unfold noise
  infer_instance

/-- Average over the noise of the last query first. -/
theorem lintegral_run_succ {σ : ℝ} (hσ : 0 < σ) (s : Fin n → X) (t : ℕ)
    {F : (Fin (t+2) → Answer) × State → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ c, F (run T B hφ hg A (t+1) (s, c)) ∂coins σ =
      ∫⁻ c, ∫⁻ w, F (next φ guess T A s t (run T B hφ hg A t (s, c)) w) ∂noise σ ∂coins σ := by
  have := isProbabilityMeasure_noise hσ
  have h1 : Measurable fun c : ℝ × (ℕ → Noise) => F (run T B hφ hg A (t+1) (s, c)) :=
    hF.comp ((run_measurable T B hφ hg A (t+1)).comp measurable_prodMk_left)
  have h2 : Measurable fun c : ℝ × (ℕ → Noise) =>
      ∫⁻ w, F (next φ guess T A s t (run T B hφ hg A t (s, c)) w) ∂noise σ :=
    Measurable.lintegral_prod_right' (f := fun a : (ℝ × (ℕ → Noise)) × Noise =>
      F (next φ guess T A s t (run T B hφ hg A t (s, a.1)) a.2))
      (hF.comp ((next_measurable T hφ hg A s t).comp (((run_measurable T B hφ hg A t).comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)))
  rw [coins, lintegral_prod _ h1.aemeasurable, lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun g => ?_
  have h3 : Measurable fun ν => F (run T B hφ hg A (t+1) (s, g, ν)) :=
    h1.comp measurable_prodMk_left
  rw [← lintegral_redraw (noise σ) t h3]
  simp only [run_succ, run_update T B hφ hg A le_rfl, Function.update_self]

/-- Comparison of two whole runs. -/
theorem run_le {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 ≤ Δ) {s s' : Fin n → X}
    (near : ∀ q, |mean φ s q - mean φ s' q| ≤ Δ) (t : ℕ)
    {F F' : (Fin (t+1) → Answer) × State → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    (c : Close σ Δ F F') :
    ∫⁻ c, F (run T B hφ hg A t (s, c)) ∂coins σ ≤ ENNReal.ofReal (Real.exp (B * (2 * Δ / σ))) *
      ∫⁻ c, F' (run T B hφ hg A t (s', c)) ∂coins σ := by
  have := isProbabilityMeasure_noise hσ
  induction t with
  | zero =>
    have start (s : Fin n → X) {F : (Fin 1 → Answer) × State → ℝ≥0∞} (hF : Measurable F) :
        ∫⁻ c, F (run T B hφ hg A 0 (s, c)) ∂coins σ =
          ∫⁻ g, F (fun _ => .inl (), B, g) ∂laplace (2 * σ) := by
      have h : Measurable fun c => F (run T B hφ hg A 0 (s, c)) :=
        hF.comp ((run_measurable T B hφ hg A 0).comp measurable_prodMk_left)
      rw [coins, lintegral_prod _ h.aemeasurable]
      refine lintegral_congr fun g => ?_
      show ∫⁻ _, F (fun _ => .inl (), B, g) ∂Measure.infinitePi (fun _ : ℕ => noise σ) = _
      rw [lintegral_const, measure_univ, mul_one]
    rw [start s hF, start s' hF']
    exact c.draw hσ hΔ hF' _ B
  | succ t ih =>
    rw [lintegral_run_succ T B hφ hg A hσ s t hF, lintegral_run_succ T B hφ hg A hσ s' t hF']
    have m (s : Fin n → X) {F : (Fin (t+2) → Answer) × State → ℝ≥0∞} (hF : Measurable F) :
        Measurable fun p => ∫⁻ w, F (next φ guess T A s t p w) ∂noise σ :=
      Measurable.lintegral_prod_right' (f := fun a : ((Fin (t+1) → Answer) × State) × Noise =>
        F (next φ guess T A s t a.1 a.2)) (hF.comp (next_measurable T hφ hg A s t))
    have c' := c.step (T := T) hσ hΔ hF hF'
      (add := fun h a => (Fin.snoc (α := fun _ => Answer) h a : Fin (t+2) → Answer))
      (v := fun h => mean φ s ((A t).val h)) (v' := fun h => mean φ s' ((A t).val h))
      (b := fun h => guess ((A t).val h))
      (fun h => snoc_meas.comp measurable_prodMk_left) fun h => near _
    exact ih (m s hF) (m s' hF') c'

omit [MeasurableSpace X] [MeasurableSpace Q] in
/-- Changing one row moves the mean of a query with values in [0,1] by at most `1/n`. -/
theorem mean_near (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (s : Fin n → X) (i : Fin n) (a : X)
    (q : Q) : |mean φ s q - mean φ (Function.update s i a) q| ≤ 1 / n := by
  have one : ∑ j, φ (q, s j) - ∑ j, φ (q, Function.update s i a j) = φ (q, s i) - φ (q, a) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Function.update_of_ne hj]
    · simp
  rw [mean, mean, ← sub_div, one, abs_div, Nat.abs_cast]
  gcongr
  exact abs_le.mpr ⟨by linarith [φ_nn (q, s i), φ_le (q, a)],
    by linarith [φ_le (q, s i), φ_nn (q, a)]⟩

/-- The law of the signals up to query `t`, for a given table. -/
noncomputable def record (σ : ℝ) (t : ℕ) : Kernel (Fin n → X) (Fin (t+1) → Answer) :=
  (Kernel.id ×ₖ Kernel.const _ (coins σ)).map (view (game T B hφ hg) A t)

theorem record_apply {σ : ℝ} (hσ : 0 < σ) (t : ℕ) (s : Fin n → X) {E : Set (Fin (t+1) → Answer)}
    (hE : MeasurableSet E) : record T B hφ hg A σ t s E =
      ∫⁻ c, E.indicator 1 (view (game T B hφ hg) A t (s, c)) ∂coins σ := by
  have hv := view_measurable (game (n := n) T B hφ hg) A t
  have := isProbabilityMeasure_noise hσ
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  have : IsProbabilityMeasure (coins σ) := by unfold coins; infer_instance
  have hs : Measurable fun c => view (game T B hφ hg) A t (s, c) := hv.comp measurable_prodMk_left
  rw [record, Kernel.map_apply _ hv, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hv measurable_prodMk_left, ← lintegral_indicator_one hE]
  exact lintegral_map (measurable_one.indicator hE) hs

/-- **Thresholdout is private.** For every analyst, the signals up to any time are
private with parameter `2 * B / (σ * n)`. The number of queries does not matter. -/
theorem record_private {σ : ℝ} (hσ : 0 < σ) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (t : ℕ) :
    Private (record (n := n) T B hφ hg A σ t) (2 * B / (σ * n)) 0 := by
  intro s i a E hE
  rw [record_apply T B hφ hg A hσ t s hE, record_apply T B hφ hg A hσ t _ hE, add_zero]
  have hF : Measurable fun p : (Fin (t+1) → Answer) × State =>
      E.indicator (1 : (Fin (t+1) → Answer) → ℝ≥0∞) p.1 :=
    (measurable_one.indicator hE).comp measurable_fst
  have h := run_le T B hφ hg A hσ (Δ := 1 / n) (by positivity)
    (mean_near φ_nn φ_le s i a) t hF hF ⟨fun _ _ _ => le_rfl, fun _ _ _ =>
      le_mul_of_one_le_left' (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity)))⟩
  rw [show (B : ℝ) * (2 * (1 / n) / σ) = 2 * B / (σ * n) by ring] at h
  exact h

end Run
end Lakatos.Mechanisms.Thresholdout
