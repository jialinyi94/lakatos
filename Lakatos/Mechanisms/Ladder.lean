import Lakatos.Inputs
import Mathlib.Data.Rat.Floor
import Lakatos.Means
import Mathlib.MeasureTheory.Function.Floor

/- The Ladder mechanism for a leaderboard (Blum, Hardt 2015). Every submission has a
loss with values in [0,1]. The board shows one score, in steps of size `η`. A
submission changes the score only if its mean loss on the table is better than the
score by more than `η`. The score then is that mean loss, rounded to a step. -/
namespace Lakatos.Mechanisms.Ladder
open MeasureTheory ProbabilityTheory ResearchGame

variable {n : ℕ} {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]

namespace Arithmetic
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
  (η : K)

/-- The number of steps from 0 to 1. -/
def steps : ℕ := ⌈1 / η⌉₊

/-- The score at the start, in steps. It is so high that the first submission
always changes it. -/
def top : ℕ := steps η + 2

/-- The score after a submission with mean loss `e`. Scores count steps. -/
def update (r : ℕ) (e : K) : ℕ := if e < r * η - η then (round (e / η)).toNat else r

/-- The score after `t` submissions. -/
def score (φ : Q × X → K) (η : K) : (t : ℕ) → (Fin n → X) × (Fin t → Q) → ℕ
  | 0, _ => top η
  | t+1, a => update η (score φ η t (a.1, fun i => a.2 i.castSucc)) (mean φ a.1 (a.2 (Fin.last t)))

end Arithmetic

variable {φ : Q × X → ℝ} (η : ℝ)

-- Retain the real API, including inference for literal arguments.
noncomputable abbrev steps := Arithmetic.steps η
noncomputable abbrev top := Arithmetic.top η
noncomputable abbrev update := Arithmetic.update η
noncomputable abbrev score (φ : Q × X → ℝ) (η : ℝ) := Arithmetic.score (n := n) φ η

theorem update_measurable : Measurable fun a : ℕ × ℝ => update η a.1 a.2 := by
  refine measurable_from_prod_countable_right fun r => ?_
  have hr : Measurable fun e : ℝ => round (e / η) := by
    simp only [round_eq]
    exact Int.measurable_floor.comp ((measurable_id.div_const η).add_const _)
  exact Measurable.ite (measurableSet_lt measurable_id (measurable_const (a := (r : ℝ) * η - η)))
    ((measurable_of_countable Int.toNat).comp hr) measurable_const

theorem score_measurable (hφ : Measurable φ) :
    (t : ℕ) → Measurable (score (n := n) φ η t)
  | 0 => measurable_const
  | t+1 => (update_measurable η).comp (((score_measurable hφ t).comp (measurable_fst.prodMk
      (measurable_pi_lambda _ fun i => (measurable_pi_apply i.castSucc).comp
        measurable_snd))).prodMk ((mean_measurable hφ).comp (measurable_fst.prodMk
          ((measurable_pi_apply (Fin.last t)).comp measurable_snd))))

/-- Signal `t` is the score after `t` submissions. The world is the table. -/
noncomputable def game (hφ : Measurable φ) : ResearchGame (Fin n → X) Q ℕ :=
  fun t => ⟨score φ η t, score_measurable η hφ t⟩

section Exact
variable {loss : Q × X → ℚ} (grid : ℚ)

/-- Rounding, including ties, and the strict improvement test commute with casting. -/
theorem update_cast (r : ℕ) (e : ℚ) :
    Arithmetic.update grid r e = update (grid : ℝ) r (e : ℝ) := by
  unfold update Arithmetic.update
  have cmp : (e : ℝ) < r * (grid : ℝ) - grid ↔ e < r * grid - grid := by norm_cast
  simp only [cmp, ← Rat.cast_div, Rat.round_cast]

omit [MeasurableSpace X] [MeasurableSpace Q] in
/-- Every board position, including the initial sentinel, is exactly the one
used by the real-valued theorem. -/
theorem score_cast (loss : Q × X → ℚ) (t : ℕ) (a : (Fin n → X) × (Fin t → Q)) :
    Arithmetic.score loss grid t a = score (fun p => (loss p : ℝ)) (grid : ℝ) t a := by
  induction t with
  | zero =>
    simp only [score, Arithmetic.score, Arithmetic.top, Arithmetic.steps, ← Int.ceil_toNat]
    rw [← Rat.cast_one (α := ℝ), ← Rat.cast_div, Rat.ceil_cast]
  | succ t ih => rw [score, Arithmetic.score, Arithmetic.score, update_cast, ih, mean_cast]

/-- Run Ladder on exact rational losses. No new private input arrives per round. -/
def rule (h : Measurable fun z => (loss z : ℝ)) :
    ResearchGame (Fin n → X) (Q × Unit) ℕ :=
  fun t => ⟨fun a => Arithmetic.score loss grid t (a.1, fun i => (a.2 i).1), by
    simp_rw [score_cast]
    exact (score_measurable (grid : ℝ) h t).comp
      (measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))⟩

/-- The existing simultaneous guarantee applies unchanged to the executable game. -/
theorem rule_game (h : Measurable fun z => (loss z : ℝ)) :
    (rule (n := n) grid h).withInputs id measurable_id (fun _ _ => ()) (fun _ => measurable_const) =
      game (grid : ℝ) h := by
  funext t
  apply Subtype.ext
  funext a
  exact score_cast grid loss t a

end Exact

section Path
variable {η} (hφ : Measurable φ) (A : Analyst Q ℕ) (s : Fin n → X)

/-- One more submission. -/
theorem signal_succ (t : ℕ) : signal (game η hφ) A (t+1) s =
    update η (signal (game η hφ) A t s) (mean φ s (action (game η hφ) A t s)) := by
  rw [(equations (game η hφ) A s (t+1)).1, (equations (game η hφ) A s t).1]
  rfl

theorem signal_zero : signal (game η hφ) A 0 s = top η := rfl

/-- A change moves the score down, to within half a step of the mean loss. -/
theorem update_spec (hη : 0 < η) {r : ℕ} {e : ℝ} (he : 0 ≤ e) :
    update η r e ≤ r ∧ update η r e * η ≤ e + η ∧
      (update η r e = r ∨ (e - η / 2 ≤ update η r e * η ∧ update η r e * η ≤ e + η / 2)) := by
  unfold update Arithmetic.update
  split_ifs with h
  · have nn : 0 ≤ round (e / η) := by
      rw [round_eq]; exact Int.floor_nonneg.mpr (by positivity)
    have cast : (((round (e / η)).toNat : ℕ) : ℝ) = (round (e / η) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg nn
    have close := abs_le.mp (abs_sub_round (e / η))
    have e1 : e / η * η = e := by field_simp
    have low : e - η / 2 ≤ round (e / η) * η := by
      have := mul_le_mul_of_nonneg_right close.2 hη.le
      linarith [sub_mul (e / η) (round (e / η) : ℝ) η]
    have high : round (e / η) * η ≤ e + η / 2 := by
      have := mul_le_mul_of_nonneg_right close.1 hη.le
      linarith [sub_mul (e / η) (round (e / η) : ℝ) η]
    rw [← cast] at low high
    refine ⟨?_, by linarith, .inr ⟨low, high⟩⟩
    have : (((round (e / η)).toNat : ℕ) : ℝ) * η ≤ r * η := by linarith
    exact_mod_cast le_of_mul_le_mul_right this hη
  · exact ⟨le_rfl, by linarith, .inl rfl⟩

theorem top_fires (hη : 0 < η) {e : ℝ} (he : e ≤ 1) : e < top η * η - η := by
  have : 1 / η ≤ steps η := Nat.le_ceil _
  have := (div_le_iff₀ hη).mp this
  rw [top, Arithmetic.top]; push_cast; linarith

/-- **The score follows the best mean loss on the table.** After one or more
submissions it is at most half a step below the smallest, and one step above. -/
theorem score_close (hη : 0 < η) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (t : ℕ) :
    (∃ i ≤ t, mean φ s (action (game η hφ) A i s) - η / 2 ≤ signal (game η hφ) A (t+1) s * η) ∧
      ∀ i ≤ t, signal (game η hφ) A (t+1) s * η ≤ mean φ s (action (game η hφ) A i s) + η := by
  have nn (q : Q) : 0 ≤ mean φ s q := (mean_mem φ_nn φ_le s q).1
  have le (q : Q) : mean φ s q ≤ 1 := (mean_mem φ_nn φ_le s q).2
  induction t with
  | zero =>
    have h := update_spec hη (r := top η) (nn (action (game η hφ) A 0 s))
    rw [signal_succ, signal_zero]
    refine ⟨⟨0, le_rfl, ?_⟩, fun i hi => ?_⟩
    · have fires := top_fires hη (le (action (game η hφ) A 0 s))
      rcases h.2.2 with e | e
      · rw [e]; linarith
      · exact e.1
    · rw [Nat.le_zero.mp hi]; exact h.2.1
  | succ t ih =>
    have h := update_spec hη (r := signal (game η hφ) A (t+1) s)
      (nn (action (game η hφ) A (t+1) s))
    rw [signal_succ]
    obtain ⟨⟨i, hi, low⟩, high⟩ := ih
    refine ⟨?_, fun j hj => ?_⟩
    · rcases h.2.2 with e | e
      · exact ⟨i, by omega, by rw [e]; exact low⟩
      · exact ⟨t+1, le_rfl, e.1⟩
    · rcases Nat.le_succ_iff.mp hj with hj | rfl
      · refine le_trans ?_ (high j hj)
        gcongr
        exact h.1
      · exact h.2.1

/-- After the first submission the score is at most 1, rounded up to a step. -/
theorem score_le (hη : 0 < η) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1) (t : ℕ) :
    signal (game η hφ) A (t+1) s ≤ steps η ∧
      signal (game η hφ) A (t+1) s ≤ signal (game η hφ) A t s := by
  have nn (q : Q) : 0 ≤ mean φ s q := (mean_mem φ_nn φ_le s q).1
  have down (t : ℕ) : signal (game η hφ) A (t+1) s ≤ signal (game η hφ) A t s := by
    rw [signal_succ]; exact (update_spec hη (nn _)).1
  refine ⟨?_, down t⟩
  induction t with
  | zero =>
    have le : mean φ s (action (game η hφ) A 0 s) ≤ 1 :=
      (mean_mem φ_nn φ_le s _).2
    rw [signal_succ, signal_zero, update, Arithmetic.update, if_pos (top_fires hη le),
      Int.toNat_le, round_eq, ← Int.lt_add_one_iff, Int.floor_lt]
    have h1 : mean φ s (action (game η hφ) A 0 s) / η ≤ 1 / η := by gcongr
    have h2 : 1 / η ≤ steps η := Nat.le_ceil _
    push_cast
    linarith
  | succ t ih => exact (down _).trans ih

end Path

section Count

/-- A decreasing sequence with values up to `D` can be read off `D` counts: for every
value `v`, how many terms are above `v`. -/
theorem read_counts {f : ℕ → ℕ} (anti : Antitone f) {D i j : ℕ} (hj : j < i) (le : f j ≤ D) :
    (Finset.univ.filter fun v : Fin D =>
      j < ((Finset.range i).filter fun j' => v.val < f j').card).card = f j := by
  have above (v : ℕ) : j < ((Finset.range i).filter fun j' => v < f j').card ↔ v < f j := by
    constructor
    · intro h
      by_contra hv
      have : ((Finset.range i).filter fun j' => v < f j') ⊆ Finset.range j := fun j' h' => by
        simp only [Finset.mem_filter, Finset.mem_range] at h' ⊢
        by_contra hj'
        exact hv (h'.2.trans_le (anti (not_lt.mp hj')))
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      omega
    · intro h
      have : Finset.range (j+1) ⊆ (Finset.range i).filter fun j' => v < f j' := fun j' h' => by
        simp only [Finset.mem_filter, Finset.mem_range] at h' ⊢
        exact ⟨by omega, h.trans_le (anti (by omega))⟩
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      omega
  simp only [above]
  rw [Fin.card_filter_val_lt, min_eq_right le]

/-- The scores before submission `i`, read off counts. -/
noncomputable def decode (η : ℝ) {D k : ℕ} (C : Fin D → Fin k) (i : ℕ) : Fin (i+1) → ℕ :=
  Fin.cons (top η) fun j => (Finset.univ.filter fun v => j.val < (C v).val).card

theorem view_decode {η : ℝ} (hη : 0 < η) (hφ : Measurable φ) (φ_nn : ∀ p, 0 ≤ φ p)
    (φ_le : ∀ p, φ p ≤ 1) (A : Analyst Q ℕ) {i k : ℕ} (hi : i < k) (s : Fin n → X) :
    ∃ C : Fin (steps η) → Fin k, view (game η hφ) A i s = decode η C i := by
  let f (j : ℕ) : ℕ := signal (game η hφ) A (j+1) s
  have anti : Antitone f := antitone_nat_of_succ_le fun j =>
    (score_le hφ A s hη φ_nn φ_le (j+1)).2
  refine ⟨fun v => ⟨((Finset.range i).filter fun j => v.val < f j).card,
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_range i)).trans_lt hi⟩, ?_⟩
  funext j
  rw [view_eq_signal]
  refine Fin.cases rfl (fun j => ?_) j
  rw [decode, Fin.cons_succ]
  exact (read_counts anti j.isLt (score_le hφ A s hη φ_nn φ_le j).1).symm

end Count

section Chance
variable {η : ℝ} (μ : Measure X) [IsProbabilityMeasure μ]

/-- All submitted losses are close to their population means. -/
theorem means_far_le (hη : 0 < η) (hφ : Measurable φ) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (A : Analyst Q ℕ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => μ).real {s | ∃ i < k, ε ≤
      |mean φ s (action (game η hφ) A i s) - population φ μ (action (game η hφ) A i s)|} ≤
      2 * k ^ (steps η + 1) * Real.exp (-2 * n * ε ^ 2) := by
  have sub : {s : Fin n → X | ∃ i < k, ε ≤
      |mean φ s (action (game η hφ) A i s) - population φ μ (action (game η hφ) A i s)|} ⊆
      ⋃ i ∈ Finset.range k, ⋃ C ∈ (Finset.univ : Finset (Fin (steps η) → Fin k)),
        {s | ε ≤ |mean φ s ((A i).val (decode η C i)) -
          population φ μ ((A i).val (decode η C i))|} := by
    rintro s ⟨i, hi, h⟩
    obtain ⟨C, hC⟩ := view_decode hη hφ φ_nn φ_le A hi s
    simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_univ, exists_prop, true_and]
    refine ⟨i, hi, C, ?_⟩
    rw [action, Function.comp_apply, hC] at h
    exact h
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc _ ≤ ∑ i ∈ Finset.range k, ∑ C : Fin (steps η) → Fin k, 2 * Real.exp (-2 * n * ε ^ 2) :=
        Finset.sum_le_sum fun i _ => (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun C _ => mean_far_le hφ φ_nn φ_le μ _ hε)
    _ = _ := by simp; ring

/-- The smallest population loss among submissions 0 to t. -/
noncomputable def best (hφ : Measurable φ) (A : Analyst Q ℕ) (η : ℝ) (t : ℕ) (s : Fin n → X) : ℝ :=
  (Finset.range (t+1)).inf' Finset.nonempty_range_add_one
    fun i => population φ μ (action (game η hφ) A i s)

/-- **Leaderboard error.** For a fixed analyst, the score is within `ε + η` of the best
population loss so far at every time up to `k`, except with the chance shown. This is a
simultaneous version of Theorem 3.1 of Blum and Hardt (2015), with a different counting
bound. -/
theorem error_le (hη : 0 < η) (hφ : Measurable φ) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (A : Analyst Q ℕ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => μ).real {s | ∃ t < k, ε + η ≤
      |signal (game η hφ) A (t+1) s * η - best μ hφ A η t s|} ≤
      2 * k ^ (steps η + 1) * Real.exp (-2 * n * ε ^ 2) := by
  refine (measureReal_mono ?_).trans (means_far_le μ hη hφ φ_nn φ_le A k hε)
  rintro s ⟨t, ht, h⟩
  by_contra good
  simp only [Set.mem_setOf_eq, not_exists, not_and, not_le] at good
  obtain ⟨⟨i, hi, low⟩, high⟩ := score_close hφ A s hη φ_nn φ_le t
  refine absurd h (not_le.mpr (abs_lt.mpr ⟨?_, ?_⟩))
  · have := (abs_lt.mp (good i (by omega))).1
    have : best μ hφ A η t s ≤ population φ μ (action (game η hφ) A i s) :=
      Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    linarith
  · obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (t+1))
      Finset.nonempty_range_add_one fun i => population φ μ (action (game η hφ) A i s)
    have hj := Finset.mem_range.mp hj
    have := (abs_lt.mp (good j (by omega))).2
    have := high j (by omega)
    rw [best, e]
    linarith

/-- Enough rows for error `ε + η` at all times up to `k`, with chance `1 - β`. -/
theorem rows {β : ℝ} (hη : 0 < η) (hφ : Measurable φ) (φ_nn : ∀ p, 0 ≤ φ p) (φ_le : ∀ p, φ p ≤ 1)
    (A : Analyst Q ℕ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (size : ((steps η + 1) * Real.log k + Real.log (2 / β)) / (2 * ε ^ 2) ≤ n) :
    (Measure.pi fun _ : Fin n => μ).real {s | ∃ t < k, ε + η ≤
      |signal (game η hφ) A (t+1) s * η - best μ hφ A η t s|} ≤ β := by
  refine (error_le μ hη hφ φ_nn φ_le A k hε.le).trans ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (k : ℝ) ^ (steps η + 1) = Real.exp ((steps η + 1) * Real.log k) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk']; congr 1; push_cast; ring
  have e2 : (2 : ℝ) = β * Real.exp (Real.log (2 / β)) := by
    rw [Real.exp_log (by positivity)]; field_simp
  rw [div_le_iff₀ (by positivity)] at size
  calc _ = β * Real.exp (Real.log (2 / β) + (steps η + 1) * Real.log k + -2 * n * ε ^ 2) := by
        rw [Real.exp_add, Real.exp_add, ← e1, ← mul_assoc, ← mul_assoc, ← e2]
    _ ≤ β * 1 := by
        gcongr
        exact Real.exp_le_one_iff.mpr (by linarith)
    _ = β := mul_one β

end Chance
end Lakatos.Mechanisms.Ladder
