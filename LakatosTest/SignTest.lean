import LakatosTest.CoinGame

/- Two methods run on the same n tasks. Under the null, each wins each task
   with probability 1/2, independently and without ties. A method is
   supported if it wins at least k tasks. The analyst may ask any number of
   agreement hints, then tests one direction once. -/
namespace LakatosTest
open Lakatos

def paired (n k : Nat) : Game :=
  ⟨n, agreement, fun d side => decide (k ≤ d.count side), false⟩

theorem count_swap (d : List Bool) (side : Bool) :
    (d.map not).count side = d.count (!side) := by
  induction d with
  | nil => rfl
  | cons b t ih => cases b <;> cases side <;> simp_all

theorem count_both (d : List Bool) : d.count true + d.count false = d.length := by
  induction d with
  | nil => rfl
  | cons b t ih => cases b <;> simp <;> omega

theorem agreement_swap (d : List Bool) (i j : Nat) :
    agreement (d.map not) i j = agreement d i j := by
  simp only [agreement, List.getElem?_map]
  rcases d[i]? with _ | b <;> rcases d[j]? with _ | c <;> try rfl
  cases b <;> cases c <;> rfl

/-- Hints agree on a history and its swap, so the analyst tests the same
direction on both, and a majority threshold can accept at most one. -/
theorem ever_swap {n k : Nat} (d : List Bool) (len : d.length < 2 * k) (a : Tester)
    (h : ever (paired n k) d a = true) : ever (paired n k) (d.map not) a = false := by
  induction a with
  | stop => simp [ever, play, playFrom]
  | ask q next ih =>
    cases q with
    | hint i j =>
      rw [everAsk] at h ⊢
      simp only [step, paired, agreement_swap] at h ⊢
      exact ih _ h
    | verify side =>
      have both := count_both d
      by_cases w : k ≤ d.count side
      · have : ¬ k ≤ d.count (!side) := by cases side <;> simp_all <;> omega
        simp [everAsk, step, paired, count_swap, this]
      · simp [everAsk, step, paired, w] at h

theorem countP_split (p q : List Bool → Bool) (l : List (List Bool)) :
    l.countP p = l.countP (fun d => p d && q d) + l.countP (fun d => p d && !q d) := by
  induction l with
  | nil => rfl
  | cons d t ih => cases hp : p d <;> cases hq : q d <;> simp [hp, hq, ih] <;> omega

theorem countP_disjoint {p q r : List Bool → Bool} {l : List (List Bool)}
    (hp : ∀ d ∈ l, p d = true → r d = true ∧ q d = false)
    (hq : ∀ d ∈ l, q d = true → r d = true) :
    l.countP p + l.countP q ≤ l.countP r := by
  induction l with
  | nil => simp
  | cons d t ih =>
    have := ih (fun d m => hp d (.tail _ m)) (fun d m => hq d (.tail _ m))
    have h1 := hp d (.head _)
    have h2 := hq d (.head _)
    simp only [List.countP_cons]
    cases hpd : p d <;> cases hqd : q d <;> cases hrd : r d <;> simp_all <;> omega

/-- For every analyst, at most `tail n k` of the 2 ^ n equally likely
histories end in false support. -/
theorem paired_errors {n k : Nat} (majority : n < 2 * k) (a : Tester) :
    errors (paired n k) a ≤ tail n k := by
  let won := fun d : List Bool => decide (k ≤ d.count true)
  show (histories n).countP (fun d => ever (paired n k) d a) ≤ _
  rw [countP_split _ won, countP_histories_swap (fun d => ever (paired n k) d a && !won d),
    ← tail_eq n k]
  have low : ∀ d ∈ histories n, d.length < 2 * k := fun d m => by
    rw [histories_length_eq m]; exact majority
  apply countP_disjoint
  · intro d m h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.2, by simp [ever_swap d (low d m) a h.1]⟩
  · intro d m h
    simp only [Bool.and_eq_true, Bool.not_eq_true', won, decide_eq_false_iff_not] at h
    have := ever_accept h.1
    simp only [paired, decide_eq_true_eq] at this
    simpa [count_swap] using this.resolve_left h.2

/-- The bound is attained by testing one direction without any hints. -/
theorem paired_tight (n k : Nat) :
    errors (paired n k) (.ask (.verify true) fun _ => .stop) = tail n k := by
  rw [← tail_eq]
  show (histories n).countP _ = _
  congr 1
  funext d
  by_cases w : k ≤ d.count true <;> simp [everAsk, step, paired, w]

theorem paired_safe {n k : Nat} (majority : n < 2 * k) (level : 20 * tail n k ≤ 2 ^ n) :
    safe (paired n k) := fun a => by
  have := paired_errors majority a
  show 20 * _ ≤ (histories n).length
  rw [length_histories]
  omega

/-- Choosing the direction after seeing the outcomes doubles the count. -/
theorem paired_either (n k : Nat) (majority : n < 2 * k) :
    (histories n).countP (fun d => (paired n k).accept d true || (paired n k).accept d false) =
      2 * tail n k := by
  have other : (histories n).countP (fun d => decide (k ≤ d.count false)) = tail n k := by
    rw [countP_histories_swap, ← tail_eq]
    simp [count_swap]
  rw [countP_split _ (fun d => decide (k ≤ d.count true)), Nat.two_mul]
  congr 1
  · rw [← tail_eq]
    exact List.countP_congr fun d _ => by simp +contextual [paired]
  · rw [← other]
    refine List.countP_congr fun d m => ?_
    have := count_both d
    have := histories_length_eq m
    simp [paired]
    omega

-- 9/256 is within 5%. Choosing afterwards gives 18/256, which is not.
theorem eightTasks : safe (paired 8 7) ∧ tail 8 7 = 9 ∧ ¬ 20 * (2 * tail 8 7) ≤ 2 ^ 8 :=
  ⟨paired_safe (by decide) (by decide), by decide, by decide⟩

-- The threshold check does not enumerate the 2 ^ 100 histories.
theorem hundredTasks : safe (paired 100 59) := paired_safe (by decide) (by decide +kernel)

#print axioms paired_errors
#print axioms paired_tight
#print axioms paired_safe
#print axioms paired_either
#print axioms eightTasks
#print axioms hundredTasks
end LakatosTest
