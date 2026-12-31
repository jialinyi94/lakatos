/- The fair coin null for the tests: every record of n two-way comparisons is
   equally likely, so probabilities are counts. -/
namespace LakatosTest

def histories : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (histories n).flatMap fun h => [true :: h, false :: h]

theorem histories_length_eq {n : Nat} {d : List Bool} (h : d ∈ histories n) : d.length = n := by
  induction n generalizing d with
  | zero => simp_all [histories]
  | succ n ih =>
    simp only [histories, List.mem_flatMap] at h
    obtain ⟨t, ht, hd⟩ := h
    have := ih ht
    simp at hd
    rcases hd with rfl | rfl <;> simp [this]

theorem countP_histories_succ (p : List Bool → Bool) (n : Nat) :
    (histories (n + 1)).countP p =
      (histories n).countP (fun d => p (true :: d)) +
      (histories n).countP (fun d => p (false :: d)) := by
  simp only [histories]
  induction histories n with
  | nil => rfl
  | cons h t ih =>
    simp only [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.countP_nil]
    omega

/-- Swapping every winner permutes the histories. -/
theorem countP_histories_swap (p : List Bool → Bool) (n : Nat) :
    (histories n).countP p = (histories n).countP (fun d => p (d.map not)) := by
  induction n generalizing p with
  | zero => simp [histories]
  | succ n ih =>
    rw [countP_histories_succ, countP_histories_succ, ih, ih (fun d => p (false :: d))]
    simp [Nat.add_comm]

/-- The number of histories of length n with at least k wins for A. -/
def tail : Nat → Nat → Nat
  | n, 0 => 2 ^ n
  | 0, _ + 1 => 0
  | n + 1, k + 1 => tail n k + tail n (k + 1)

theorem length_histories (n : Nat) : (histories n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := countP_histories_succ (fun _ => true) n
    simp at this
    omega

theorem tail_eq (n k : Nat) :
    (histories n).countP (fun d => decide (k ≤ d.count true)) = tail n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [histories, tail]
  | succ n ih =>
    cases k with
    | zero => simp [tail, length_histories]
    | succ k =>
      rw [countP_histories_succ, tail, ← ih k, ← ih (k + 1)]
      simp

end LakatosTest
