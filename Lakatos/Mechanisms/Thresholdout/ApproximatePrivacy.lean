import Lakatos.Mechanisms.Thresholdout.Segments

/- An approximate privacy bound for the record of Thresholdout, with an explicit `δ`.
The record is read off a run on histories. -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory ProbabilityTheory ResearchGame
open scoped ENNReal

/-- The signals at time `t` for a history. Signal zero says nothing. -/
def shown (t : ℕ) (h : ℕ → Answer) : Fin (t+1) → Answer := Fin.cons (.inl ()) fun j => h j

theorem shown_measurable (t : ℕ) : Measurable (shown t) :=
  measurable_pi_lambda _ (Fin.cases (by simp [shown]) fun j => by
    simpa [shown] using measurable_pi_apply j.val)

theorem shown_succ (t : ℕ) (h : ℕ → Answer) :
    shown (t+1) h = Fin.snoc (α := fun _ => Answer) (shown t h) (h t) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last, ← Fin.succ_last]; simp [shown]
  · rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [shown]
    · rw [← Fin.succ_castSucc]; simp [shown]

/-- The history behind a record. -/
noncomputable def collect : (t : ℕ) → (Fin (t+1) → Answer) → History
  | 0, _ => (0, fun _ => .inl ())
  | t+1, y => extend (collect t fun i => y i.castSucc) (y (Fin.last _))

theorem collect_measurable : (t : ℕ) → Measurable (collect t)
  | 0 => measurable_const
  | t+1 => extend_measurable.comp (((collect_measurable t).comp
      (measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc)).prodMk
        (measurable_pi_apply _))

section Link
variable {n : ℕ} {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] {φ : Q × X → ℝ}
  {guess : Q → ℝ} (T : ℝ) (B : ℕ) (hφ : Measurable φ) (hg : Measurable guess)
  (A : Analyst Q Answer)

/-- The query chosen after a history in which budget is left. -/
def pick (h : History) : Q := (A h.1).val (shown h.1 h.2)

theorem pick_measurable : Measurable (pick A) :=
  measurable_from_prod_countable_right fun t => (A t).property.comp (shown_measurable t)

theorem pick_eq {h : History} {t : ℕ} (e : h.1 = t) : pick A h = (A t).val (shown t h.2) := by
  subst e; rfl

/-- The record and the history agree. While budget is left, every query so far has an
answer. -/
def Agree (t : ℕ) (p : (Fin (t+1) → Answer) × State) : Prop :=
  p.1 = shown t (collect t p.1).2 ∧ (p.2.1 ≠ 0 → (collect t p.1).1 = t) ∧
    (collect t p.1).1 ≤ t ∧ ∀ j, (collect t p.1).1 ≤ j → (collect t p.1).2 j = .inl ()

omit [MeasurableSpace X] in
theorem next_agree {s : Fin n → X} {t : ℕ} {p : (Fin (t+1) → Answer) × State} (w : Noise)
    (a : Agree t p) : Agree (t+1) (next φ guess T A s t p w) ∧
      (collect (t+1) (next φ guess T A s t p w).1, (next φ guess T A s t p w).2) =
        move T (fun h => mean φ s (pick A h)) (fun h => guess (pick A h))
          (collect t p.1, p.2) w := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  have col (x : Answer) : collect (t+1) (Fin.snoc (α := fun _ => Answer) p.1 x) =
      extend (collect t p.1) x := by simp [collect]
  by_cases h0 : p.2.1 = 0
  · have st (v b : ℝ) : step T p.2 v b w = (p.2, .inl ()) := by simp [step, h0]
    simp only [next, move, st, col, extend_refusal, and_true]
    refine ⟨?_, fun h => absurd h0 h, by simp only [col, extend_refusal]; omega, ?_⟩
    · simp only [col, extend_refusal]
      rw [shown_succ, ← a1, a4 t a3]
    · simpa only [col, extend_refusal] using a4
  · have ht := a2 h0
    have hq : pick A (collect t p.1) = (A t).val p.1 := by rw [pick_eq A ht, ← a1]
    obtain ⟨x, hx⟩ : ∃ x, (step T p.2 (mean φ s ((A t).val p.1)) (guess ((A t).val p.1)) w).2 =
        .inr x := by
      simp only [step, h0, if_false]; split_ifs <;> exact ⟨_, rfl⟩
    simp only [next, move, hq, hx, col, and_true]
    have sh (y : Answer) : shown t (Function.update (collect t p.1).2 t y) = p.1 := by
      rw [a1]
      funext i
      refine Fin.cases rfl (fun i => ?_) i
      simp only [shown, Fin.cons_succ]
      rw [Function.update_of_ne (by omega), ← shown, ← a1]
    refine ⟨?_, fun _ => ?_, ?_, fun j hj => ?_⟩
    · simp only [col, extend_number, ht]
      rw [shown_succ, sh, Function.update_self]
    · simp only [col, extend_number, ht]
    · simp only [col, extend_number, ht, le_refl]
    · simp only [col, extend_number, ht] at hj ⊢
      rw [Function.update_of_ne (by omega)]
      exact a4 j (by omega)

theorem run_agree (t : ℕ) (w : World n X) : Agree t (run T B hφ hg A t w) := by
  induction t with
  | zero =>
    refine ⟨?_, fun _ => rfl, le_rfl, fun _ _ => rfl⟩
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  | succ t ih => rw [run_succ]; exact (next_agree T A _ ih).1

/-- The law of the run, in terms of histories. -/
theorem lintegral_run {σ : ℝ} (hσ : 0 < σ) (s : Fin n → X) (t : ℕ)
    {G : History × State → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ c, G (collect t (run T B hφ hg A t (s, c)).1, (run T B hφ hg A t (s, c)).2)
        ∂coins laplace σ =
      ∫⁻ g, after σ T (fun h => mean φ s (pick A h)) (fun h => guess (pick A h)) t G
        ((0, fun _ => .inl ()), B, g) ∂laplace (2 * σ) := by
  have := isProbabilityMeasure_noise laplace_shifts hσ
  have hv : Measurable fun h => mean φ s (pick A h) :=
    (mean_measurable hφ).comp (measurable_const.prodMk (pick_measurable A))
  have hb : Measurable fun h => guess (pick A h) := hg.comp (pick_measurable A)
  have mc (t : ℕ) {G : History × State → ℝ≥0∞} (hG : Measurable G) :
      Measurable fun p : (Fin (t+1) → Answer) × State => G (collect t p.1, p.2) :=
    hG.comp (((collect_measurable t).comp measurable_fst).prodMk measurable_snd)
  induction t generalizing G with
  | zero =>
    have h : Measurable fun c : ℝ × (ℕ → Noise) => G (collect 0 (run T B hφ hg A 0 (s, c)).1,
        (run T B hφ hg A 0 (s, c)).2) :=
      (mc 0 hG).comp ((run_measurable T B hφ hg A 0).comp measurable_prodMk_left)
    rw [coins, lintegral_prod _ h.aemeasurable]
    refine lintegral_congr fun g => ?_
    show ∫⁻ _, G ((0, fun _ => .inl ()), B, g)
      ∂Measure.infinitePi (fun _ : ℕ => noise laplace σ) = _
    rw [lintegral_const, measure_univ, mul_one]
    rfl
  | succ t ih =>
    rw [lintegral_run_succ T B hφ hg A laplace_shifts hσ s t (mc (t+1) hG), after_succ,
      ← ih (after_measurable hσ hv hb 1 hG)]
    refine lintegral_congr fun c => lintegral_congr fun w => ?_
    rw [(next_agree T A w (run_agree T B hφ hg A t (s, c))).2]
    rfl

/-- The chance of an event about the record, in terms of histories. -/
theorem record_value {σ : ℝ} (hσ : 0 < σ) (t : ℕ) (s : Fin n → X) {E : Set (Fin (t+1) → Answer)}
    (hE : MeasurableSet E) : record T B hφ hg A laplace σ t s E =
      value σ T (fun h => mean φ s (pick A h)) (fun h => guess (pick A h)) t
        (fun y => E.indicator 1 (shown t y.1.2)) B (0, fun _ => .inl ()) := by
  have hF : Measurable fun y : History × State =>
      E.indicator (1 : (Fin (t+1) → Answer) → ℝ≥0∞) (shown t y.1.2) :=
    (measurable_one.indicator hE).comp ((shown_measurable t).comp (by fun_prop))
  rw [record_apply T B hφ hg A laplace_shifts hσ t s hE, value,
    ← lintegral_run T B hφ hg A hσ s t hF]
  exact lintegral_congr fun c => congrArg _ (run_agree T B hφ hg A t (s, c)).1

/-- **A second privacy bound.** Let `p` be a power of 2, at least 2, and let
`u = 2 / (σ n)` be the cost of one unit of budget. For every `a`, the record is private
with parameters `a` and `exp (B p (p-1) u^2 / 2 - a (p-1))`. The second parameter is
below 1 exactly when `a > B p u^2 / 2`. -/
theorem record_private_approx {σ : ℝ} (hσ : 0 < σ) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (t : ℕ) (j : ℕ) (a : ℝ) : Private (record (n := n) T B hφ hg A laplace σ t) a
      (ENNReal.ofReal (Real.exp (B * (2 ^ (j+1) * (2 ^ (j+1) - 1) * (2 / (σ * n)) ^ 2 / 2) -
        a * (2 ^ (j+1) - 1)))) := by
  intro s i x E hE
  have hp : (1 : ℝ) < 2 ^ (j+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent (2 ^ (j+1))
  have hv (s : Fin n → X) : Measurable fun h => mean φ s (pick A h) :=
    (mean_measurable hφ).comp (measurable_const.prodMk (pick_measurable A))
  have hF : Measurable fun h : History =>
      E.indicator (1 : (Fin (t+1) → Answer) → ℝ≥0∞) (shown t h.2) :=
    (measurable_one.indicator hE).comp ((shown_measurable t).comp measurable_snd)
  have one (y : Fin (t+1) → Answer) : E.indicator (1 : (Fin (t+1) → Answer) → ℝ≥0∞) y ^ q =
      E.indicator 1 y := by
    by_cases h : y ∈ E
    · simp [h]
    · simp [h, hq.symm.pos]
  have main := value_le (σ := σ) (T := T) (Δ := 1 / n) hσ (by positivity) (hv s)
    (hv (Function.update s i x)) (hg.comp (pick_measurable A))
    (fun h => mean_near φ_nn φ_le s i x (pick A h)) t hq hF B (0, fun _ => .inl ())
  simp only [one, Nat.sub_zero] at main
  rw [record_value T B hφ hg A hσ t s hE, record_value T B hφ hg A hσ t _ hE]
  refine main.trans ((split_le (a := a) hq _).trans_eq ?_)
  congr 4
  ring

end Link
end Lakatos.Mechanisms.Thresholdout
