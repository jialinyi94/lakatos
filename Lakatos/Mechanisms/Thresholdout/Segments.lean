import Lakatos.Mechanisms.Thresholdout.Privacy
import Lakatos.Privacy.Moments

/- Steps towards a second privacy bound for Thresholdout. A run with budget `k+1` is a
run with budget 1, followed by a run with budget `k` from the point where the first one
stopped. The comparison of averages for budget 1 then multiplies. -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory ProbabilityTheory ResearchGame
open scoped ENNReal

/-- The number of answers so far, and the answers. Refusals are not recorded, so the
number also says when the budget ran out. -/
abbrev History := ℕ × (ℕ → Answer)

open Classical in
/-- Record an answer. A refusal changes nothing. -/
noncomputable def extend (h : History) (a : Answer) : History :=
  if a ∈ Set.range Sum.inl then h else (h.1 + 1, Function.update h.2 h.1 a)

theorem extend_refusal (h : History) : extend h (.inl ()) = h := if_pos ⟨(), rfl⟩

theorem extend_number (h : History) (x : ℝ) :
    extend h (.inr x) = (h.1 + 1, Function.update h.2 h.1 (.inr x)) := if_neg (by simp)

theorem extend_measurable : Measurable fun a : History × Answer => extend a.1 a.2 := by
  refine Measurable.ite (measurable_snd measurableSet_range_inl) measurable_fst
    (((measurable_of_countable fun k : ℕ => k + 1).comp
      (measurable_fst.comp measurable_fst)).prodMk (measurable_pi_lambda _ fun j => ?_))
  simp only [Function.update_apply]
  exact Measurable.ite (measurableSet_eq_fun measurable_const
    (measurable_fst.comp measurable_fst)) measurable_snd
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))

section Chain
variable {σ T : ℝ} {v b : History → ℝ}

/-- One query, when the mean on the table and the guess are functions of the history. -/
noncomputable def move (T : ℝ) (v b : History → ℝ) (p : History × State) (w : Noise) :
    History × State :=
  (extend p.1 (step T p.2 (v p.1) (b p.1) w).2, (step T p.2 (v p.1) (b p.1) w).1)

theorem move_measurable (hv : Measurable v) (hb : Measurable b) :
    Measurable fun a : (History × State) × Noise => move T v b a.1 a.2 := by
  have hr := (step_measurable T).comp ((measurable_snd.comp measurable_fst).prodMk
    (((hv.comp (measurable_fst.comp measurable_fst)).prodMk
      (hb.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd (α := History × State) (β := Noise))))
  exact (extend_measurable.comp ((measurable_fst.comp measurable_fst).prodMk hr.snd)).prodMk hr.fst

/-- The average of `F` after `r` more queries. -/
noncomputable def after (σ T : ℝ) (v b : History → ℝ) :
    ℕ → (History × State → ℝ≥0∞) → History × State → ℝ≥0∞
  | 0, F => F
  | r+1, F => fun p => ∫⁻ w, after σ T v b r F (move T v b p w) ∂noise laplace σ

theorem after_measurable (hσ : 0 < σ) (hv : Measurable v) (hb : Measurable b) (r : ℕ)
    {F : History × State → ℝ≥0∞} (hF : Measurable F) : Measurable (after σ T v b r F) := by
  have := isProbabilityMeasure_noise laplace_shifts hσ
  induction r with
  | zero => exact hF
  | succ r ih =>
    exact Measurable.lintegral_prod_right'
      (f := fun a : (History × State) × Noise => after σ T v b r F (move T v b a.1 a.2))
      (ih.comp (move_measurable hv hb))

/-- The last query can also be averaged first. -/
theorem after_succ (r : ℕ) (F : History × State → ℝ≥0∞) :
    after σ T v b (r+1) F = after σ T v b r (after σ T v b 1 F) := by
  induction r with
  | zero => rfl
  | succ r ih => funext p; rw [after, ih]; rfl

/-- Nothing happens without budget. -/
theorem after_empty (hσ : 0 < σ) (r : ℕ) (F : History × State → ℝ≥0∞) (h : History) (g : ℝ) :
    after σ T v b r F (h, 0, g) = F (h, 0, g) := by
  have := isProbabilityMeasure_noise laplace_shifts hσ
  induction r with
  | zero => rfl
  | succ r ih => simp [after, move, step, extend_refusal, ih]

/-- The law after `r` more queries. -/
theorem exists_law (hσ : 0 < σ) (hv : Measurable v) (hb : Measurable b) (r : ℕ) :
    ∃ K : Kernel (History × State) (History × State), IsMarkovKernel K ∧
      ∀ F : History × State → ℝ≥0∞, Measurable F → ∀ p, ∫⁻ y, F y ∂K p = after σ T v b r F p := by
  have := isProbabilityMeasure_noise laplace_shifts hσ
  have hm := move_measurable (T := T) hv hb
  induction r with
  | zero => exact ⟨Kernel.id, inferInstance, fun F hF p => by
      rw [Kernel.id_apply, lintegral_dirac' _ hF]; rfl⟩
  | succ r ih =>
    obtain ⟨K, hK, law⟩ := ih
    refine ⟨K ∘ₖ (Kernel.id ×ₖ Kernel.const _ (noise laplace σ)).map (fun a => move T v b a.1 a.2),
      have := Kernel.IsMarkovKernel.map
        (Kernel.id ×ₖ Kernel.const (History × State) (noise laplace σ)) hm
      inferInstance, fun F hF p => ?_⟩
    have ha := after_measurable (T := T) hσ hv hb r hF
    rw [Kernel.lintegral_comp _ _ _ hF, lintegral_congr fun y => law F hF y,
      Kernel.map_apply _ hm, lintegral_map ha hm, Kernel.prod_apply, Kernel.id_apply,
      Kernel.const_apply, Measure.dirac_prod]
    exact lintegral_map (ha.comp hm) measurable_prodMk_left

/-- The average of `F` after `r` more queries, with budget `k` and a new threshold. -/
noncomputable def value (σ T : ℝ) (v b : History → ℝ) (r : ℕ) (F : History × ℕ → ℝ≥0∞)
    (k : ℕ) (h : History) : ℝ≥0∞ :=
  ∫⁻ g, after σ T v b r (fun y => F (y.1, y.2.1)) (h, k, g) ∂laplace (2 * σ)

theorem value_measurable (hσ : 0 < σ) (hv : Measurable v) (hb : Measurable b) (r : ℕ)
    {F : History × ℕ → ℝ≥0∞} (hF : Measurable F) (k : ℕ) :
    Measurable (value σ T v b r F k) := by
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  exact Measurable.lintegral_prod_right'
    (f := fun a : History × ℝ => after σ T v b r (fun y => F (y.1, y.2.1)) (a.1, k, a.2))
    ((after_measurable hσ hv hb r (hF.comp (by fun_prop))).comp (by fun_prop))

/-- Averages respect bounds. -/
theorem value_mono (hσ : 0 < σ) (hv : Measurable v) (hb : Measurable b) (r : ℕ) {C : ℝ≥0∞}
    {F G : History × ℕ → ℝ≥0∞} (hG : Measurable G) (le : ∀ y, F y ≤ C * G y) (k : ℕ)
    (h : History) : value σ T v b r F k h ≤ C * value σ T v b r G k h := by
  have hG' : Measurable fun y : History × State => G (y.1, y.2.1) := hG.comp (by fun_prop)
  have main (r : ℕ) (p : History × State) : after σ T v b r (fun y => F (y.1, y.2.1)) p ≤
      C * after σ T v b r (fun y => G (y.1, y.2.1)) p := by
    induction r generalizing p with
    | zero => exact le _
    | succ r ih =>
      refine (lintegral_mono fun w => ih _).trans_eq (lintegral_const_mul _ ?_)
      exact (after_measurable hσ hv hb r hG').comp
        ((move_measurable hv hb).comp measurable_prodMk_left)
  refine (lintegral_mono fun g => main r _).trans_eq (lintegral_const_mul _ ?_)
  exact (after_measurable hσ hv hb r hG').comp (by fun_prop)

/-- **The run continues from the stop.** The value of a run that stopped with the
first use of budget is the value of the rest, with budget `k`. -/
noncomputable def resume (σ T : ℝ) (v b : History → ℝ) (N : ℕ) (F : History → ℝ≥0∞) (k : ℕ)
    (y : History × ℕ) : ℝ≥0∞ :=
  if y.2 = 0 then value σ T v b (N - y.1.1) (fun z => F z.1) k y.1 else F y.1

theorem resume_measurable (hσ : 0 < σ) (hv : Measurable v) (hb : Measurable b) (N : ℕ)
    {F : History → ℝ≥0∞} (hF : Measurable F) (k : ℕ) : Measurable (resume σ T v b N F k) := by
  refine Measurable.ite (measurable_snd (measurableSet_singleton 0)) ?_ (hF.comp measurable_fst)
  have h : Measurable fun a : ℕ × History => value σ T v b (N - a.1) (fun z => F z.1) k a.2 :=
    measurable_from_prod_countable_right fun n =>
      value_measurable hσ hv hb (N - n) (hF.comp measurable_fst) k
  exact h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_fst)

theorem after_split (hσ : 0 < σ) (hv : Measurable v) (hb : Measurable b) (N : ℕ)
    {F : History → ℝ≥0∞} (hF : Measurable F) (k r : ℕ) (h : History) (g : ℝ) (hr : r = N - h.1) :
    after σ T v b r (fun y => F y.1) (h, k+1, g) =
      after σ T v b r (fun y => resume σ T v b N F k (y.1, y.2.1)) (h, 1, g) := by
  have := isProbabilityMeasure_laplace hσ
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  induction r generalizing h g with
  | zero => simp [after, resume]
  | succ r ih =>
    have hR := resume_measurable (T := T) hσ hv hb N hF k
    have m1 := after_measurable (T := T) hσ hv hb r (hF.comp measurable_fst)
    have m2 := after_measurable (T := T) hσ hv hb r
      (F := fun y => resume σ T v b N F k (y.1, y.2.1)) (hR.comp (by fun_prop))
    have he : Measurable fun a : State × Answer => (extend h a.2, a.1) :=
      (extend_measurable.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst
    have s1 := lintegral_step laplace_shifts (T := T) hσ (m1.comp he) k g (v h) (b h)
    have s2 := lintegral_step laplace_shifts (T := T) hσ (m2.comp he) 0 g (v h) (b h)
    refine s1.trans (Eq.trans ?_ s2.symm)
    refine congrArg₂ (· + ·) (congrArg (· * _) (lintegral_congr fun x => ?_))
      (congrArg (· * _) (ih _ _ (by rw [extend_number]; simp only; omega)))
    simp only [Function.comp_apply, after_empty hσ]
    rw [lintegral_const, measure_univ, mul_one, resume, if_pos rfl, value, extend_number,
      show N - (h.1 + 1) = r by omega]
    rfl

/-- Two runs compare as in `Close`, at any later time. -/
theorem after_close {v' : History → ℝ} {Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 ≤ Δ) (hv : Measurable v)
    (hv' : Measurable v') (hb : Measurable b) (near : ∀ h, |v h - v' h| ≤ Δ) (r : ℕ)
    {F F' : History × State → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    (c : Close σ Δ F F') : Close σ Δ (after σ T v b r F) (after σ T v' b r F') := by
  induction r with
  | zero => exact c
  | succ r ih =>
    exact ih.step laplace_shifts (T := T) hσ hΔ (AddSubgroup.mem_top _)
      (after_measurable hσ hv hb r hF)
      (after_measurable hσ hv' hb r hF') (add := extend) (v := v) (v' := v') (b := b)
      (fun h => extend_measurable.comp measurable_prodMk_left) near fun _ => AddSubgroup.mem_top _

/-- **One unit of budget.** The comparison of averages for a run with budget 1. -/
theorem segment_le {v' : History → ℝ} {Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 ≤ Δ) (hv : Measurable v)
    (hv' : Measurable v') (hb : Measurable b) (near : ∀ h, |v h - v' h| ≤ Δ) (r : ℕ) (h : History)
    {j : ℕ} {q : ℝ} (hq : (2 ^ j : ℝ).HolderConjugate q) {F : History × ℕ → ℝ≥0∞}
    (hF : Measurable F) : value σ T v b r F 1 h ≤
      ENNReal.ofReal (Real.exp ((2 ^ j - 1) * (2 * Δ / σ) ^ 2 / 2)) *
        (value σ T v' b r (fun y => F y ^ q) 1 h) ^ (1 / q) := by
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  have proj : Measurable fun y : History × State => (y.1, y.2.1) := by fun_prop
  have start : Measurable fun g : ℝ => ((h, 1, g) : History × State) := by fun_prop
  have law {v : History → ℝ} (hv : Measurable v) : ∃ P : Measure (History × ℕ),
      IsProbabilityMeasure P ∧ ∀ F, Measurable F → ∫⁻ y, F y ∂P = value σ T v b r F 1 h := by
    obtain ⟨K, hK, avg⟩ := exists_law (T := T) hσ hv hb r
    refine ⟨((K ∘ₘ (laplace (2 * σ)).map fun g => (h, 1, g))).map fun y => (y.1, y.2.1),
      have := Measure.isProbabilityMeasure_map (μ := laplace (2 * σ)) start.aemeasurable
      Measure.isProbabilityMeasure_map proj.aemeasurable, fun F hF => ?_⟩
    have hF' : Measurable fun y : History × State => F (y.1, y.2.1) := hF.comp proj
    rw [lintegral_map hF proj, Measure.lintegral_bind K.aemeasurable hF'.aemeasurable,
      lintegral_congr fun p => avg _ hF' p,
      lintegral_map (after_measurable hσ hv hb r hF') start]
    rfl
  obtain ⟨P, hP, avgP⟩ := law hv
  obtain ⟨Q, hQ, avgQ⟩ := law hv'
  have within {v v' : History → ℝ} (hv : Measurable v) (hv' : Measurable v')
      (near : ∀ h, |v h - v' h| ≤ Δ) {P Q : Measure (History × ℕ)}
      (avgP : ∀ F, Measurable F → ∫⁻ y, F y ∂P = value σ T v b r F 1 h)
      (avgQ : ∀ F, Measurable F → ∫⁻ y, F y ∂Q = value σ T v' b r F 1 h) :
      Within (2 * Δ / σ) P Q := by
    intro E hE
    have hI : Measurable (E.indicator (1 : History × ℕ → ℝ≥0∞)) := measurable_one.indicator hE
    have hI' : Measurable fun y : History × State =>
        E.indicator (1 : History × ℕ → ℝ≥0∞) (y.1, y.2.1) := hI.comp proj
    rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE, avgP _ hI, avgQ _ hI]
    have c := after_close (T := T) hσ hΔ hv hv' hb near r hI' hI' ⟨fun _ _ _ => le_rfl,
      fun _ _ _ => le_mul_of_one_le_left' (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity)))⟩
    simpa [value] using c.draw laplace_shifts hσ hΔ (AddSubgroup.mem_top _)
      (after_measurable hσ hv' hb r hI') h 1
  have main := average_le (within hv hv' near avgP avgQ)
    (within hv' hv (fun h => by rw [abs_sub_comm]; exact near h) avgQ avgP) hq hF
  rwa [avgP F hF, avgQ _ (hF.pow_const q)] at main

/-- **The whole budget.** The factors for single units multiply. -/
theorem value_le {v' : History → ℝ} {Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 ≤ Δ) (hv : Measurable v)
    (hv' : Measurable v') (hb : Measurable b) (near : ∀ h, |v h - v' h| ≤ Δ) (N : ℕ)
    {j : ℕ} {q : ℝ} (hq : (2 ^ j : ℝ).HolderConjugate q) {F : History → ℝ≥0∞}
    (hF : Measurable F) (k : ℕ) (h : History) : value σ T v b (N - h.1) (fun y => F y.1) k h ≤
      ENNReal.ofReal (Real.exp (k * ((2 ^ j - 1) * (2 * Δ / σ) ^ 2 / 2))) *
        (value σ T v' b (N - h.1) (fun y => F y.1 ^ q) k h) ^ (1 / q) := by
  have := isProbabilityMeasure_laplace (show 0 < 2 * σ by positivity)
  have hq0 : q ≠ 0 := hq.symm.pos.ne'
  have root (x : ℝ≥0∞) : (x ^ q) ^ (1 / q) = x := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0, ENNReal.rpow_one]
  induction k generalizing h with
  | zero =>
    simp only [value, after_empty hσ, lintegral_const, measure_univ, mul_one, root]
    simp
  | succ k ih =>
    set c := (2 ^ j - 1) * (2 * Δ / σ) ^ 2 / 2
    have split {v : History → ℝ} (hv : Measurable v) {F : History → ℝ≥0∞} (hF : Measurable F) :
        value σ T v b (N - h.1) (fun y => F y.1) (k+1) h =
          value σ T v b (N - h.1) (resume σ T v b N F k) 1 h :=
      lintegral_congr fun g => after_split hσ hv hb N hF k _ h g rfl
    have hFq : Measurable fun h => F h ^ q := hF.pow_const q
    have mR := resume_measurable (T := T) hσ hv' hb N hFq k
    have point (y : History × ℕ) : resume σ T v b N F k y ≤ ENNReal.ofReal (Real.exp (k * c)) *
        (resume σ T v' b N (fun h => F h ^ q) k y) ^ (1 / q) := by
      unfold resume
      split_ifs
      · exact ih y.1
      · rw [root]
        have : 0 ≤ c := by
          have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
          have : 0 ≤ (2 ^ j - 1 : ℝ) := by linarith
          positivity
        exact le_mul_of_one_le_left' (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity)))
    rw [split hv hF, split hv' hFq]
    have seg := segment_le (T := T) hσ hΔ hv hv' hb near (N - h.1) h hq (mR.pow_const (1 / q))
    have back (x : ℝ≥0∞) : (x ^ (1 / q)) ^ q = x := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0, ENNReal.rpow_one]
    simp only [back] at seg
    calc _ ≤ _ := value_mono hσ hv hb _ (mR.pow_const (1 / q)) point 1 h
      _ ≤ _ := mul_le_mul_right seg _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3
          push_cast
          ring

end Chain
end Lakatos.Mechanisms.Thresholdout
