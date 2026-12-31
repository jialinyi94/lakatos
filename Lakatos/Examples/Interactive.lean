import Lakatos.Methods.Interaction

/- A fixed protected sample of independent fair bits under the null.
   Support requires one side to win every trial. -/
namespace Lakatos.Examples.Interactive
open Methods

def first (data : List Bool) (_ _ : Nat) := data.headD false

def sweep (size : Nat) (data : List Bool) (side : Bool) : Bool :=
  data = List.replicate size side

def guarded : Protocol := ⟨5, agreement, sweep 5, false⟩
def leaked : Protocol := ⟨5, first, sweep 5, false⟩
def resetFive : Protocol := ⟨5, agreement, sweep 5, true⟩
def bothSix : Protocol := ⟨6, agreement, sweep 6, true⟩

-- Any accepted path lies in the same two-element set, even with retries.
theorem extreme (m : Protocol) (rule : m.accept = sweep m.size) (d : List Bool) (a : Analyst)
    (h : ever m d a = true) :
    d = List.replicate m.size true ∨ d = List.replicate m.size false := by
  simpa [rule, sweep] using ever_accept h

def allA := List.replicate 5 true
def allB := List.replicate 5 false

theorem sameHints (i j : Nat) : agreement allA i j = agreement allB i j := by
  simp only [agreement, allA, allB, List.getElem?_replicate]
  split <;> split <;> simp

-- No analyst can obtain support on both extreme histories: hints agree
-- along their entire common path, and the first verification closes the run.
theorem cannotSeparate (a : Analyst) :
    ever guarded allA a = false ∨ ever guarded allB a = false := by
  induction a with
  | stop => simp [ever, play]
  | ask q next ih =>
    cases q with
    | hint i j =>
      simp only [everAsk, step, guarded, sameHints]
      exact ih (.bit (agreement allB i j))
    | verify side => cases side <;> simp [everAsk, step, guarded, sweep, allA, allB]

theorem guardedBound (a : Analyst) : errors guarded a ≤ 1 := by
  have count (x : List Bool) (absent : ∀ d, ever guarded d a = true → d = x)
      (one : (histories 5).countP (· == x) = 1) : errors guarded a ≤ 1 := by
    rw [← one]
    exact List.countP_mono_left fun d _ e => beq_iff_eq.mpr (absent d e)
  rcases cannotSeparate a with ha | hb
  · apply count allB _ (by decide)
    intro d e
    exact (extreme guarded rfl d a e).resolve_left (by intro eq; subst d; simp_all [allA, guarded])
  · apply count allA _ (by decide)
    intro d e
    exact (extreme guarded rfl d a e).resolve_right (by intro eq; subst d; simp_all [allB, guarded])

theorem guardedValid : safe guarded :=
  fun a => Nat.le_trans (Nat.mul_le_mul_left 20 (guardedBound a)) (by decide)

-- A common error event covers the entire family, regardless of how the
-- questions are interleaved or which branch is reported. Same fixed sample.
theorem sixSimultaneous (m : Protocol) (size : m.size = 6) (rule : m.accept = sweep 6) :
    simultaneous m := by
  intro pick
  apply Nat.le_trans (Nat.mul_le_mul_left 20 (branchErrors_le m pick))
  rw [size, rule]
  decide

theorem bothValid : safe bothSix :=
  simultaneousImpliesSafe (sixSimultaneous bothSix rfl rfl)

def tryA := Analyst.ask (.verify true) fun _ => .stop
def followHint := Analyst.ask (.hint 0 1) fun
  | .bit side => .ask (.verify side) fun _ => .stop
  | _ => .stop
def tryBoth := Analyst.ask (.verify true) fun _ => .ask (.verify false) fun _ => .stop

-- A chooser that reports A's branch if successful, otherwise B's.
def selectBranch (m : Protocol) (d : List Bool) : Analyst :=
  if ever m d tryA then tryA else .ask (.verify false) fun _ => .stop

theorem singlePathOnly : safe guarded ∧ ¬ simultaneous guarded := by
  refine ⟨guardedValid, fun h => ?_⟩
  exact (by decide : ¬ (20 * branchErrors guarded (selectBranch guarded)
    ≤ (histories guarded.size).length)) (h (selectBranch guarded))

theorem exactBranchCounts :
    branchErrors guarded (selectBranch guarded) = 2 ∧
    branchErrors bothSix (selectBranch bothSix) = 2 := by decide

theorem tight : errors guarded tryA = 1 ∧ errors leaked followHint = 2 ∧
    errors resetFive tryBoth = 2 ∧ errors bothSix tryBoth = 2 := by decide

-- Both initial hints are balanced, yet only one exposes the choice of direction.
-- An unconditional 1/32 bound need not hold conditionally after a hint.
theorem firstBit :
    (histories 5).countP (fun d => first d 0 1) = 16 ∧
    (histories 5).countP (fun d => agreement d 0 1) = 16 ∧
    (histories 5).countP (fun d => agreement d 0 1 && ever guarded d tryA) = 1 := by
  decide

theorem leakFails : ¬ safe leaked :=
  fun h => (by decide : ¬ (20 * errors leaked followHint ≤ (histories leaked.size).length))
    (h followHint)

theorem resetFails : ¬ safe resetFive :=
  fun h => (by decide : ¬ (20 * errors resetFive tryBoth ≤ (histories resetFive.size).length))
    (h tryBoth)

-- A host that publishes both successors of one prefix violates the protocol.
-- No individual branch contains evidence of its sibling.
theorem fork :
    check guardedValid ⟨allB, [.hint 0 1, .verify true]⟩ [.bit true, .closed] = true ∧
    check guardedValid ⟨allB, [.hint 0 1, .verify false]⟩ [.bit true, .supported] = true ∧
    check guardedValid ⟨allB, [.hint 0 1, .verify true, .verify false]⟩
      [.bit true, .closed, .supported] = false := by decide

theorem forkRisk :
    (histories 5).countP (fun d =>
      check guardedValid ⟨d, [.hint 0 1, .verify true]⟩ [.bit true, .supported] ||
      check guardedValid ⟨d, [.hint 0 1, .verify false]⟩ [.bit true, .supported]) = 2 := by
  decide

def sample : Record := ⟨List.replicate 6 false, [.verify true, .hint 0 1, .verify false]⟩
theorem exampleReceipt :
    Certified (goal bothSix) (replay bothSix) sample [.miss, .bit true, .supported] :=
  ⟨⟨rfl, bothValid⟩, by decide⟩

example : replay guarded ⟨allB, [.verify true, .verify false]⟩ = none := by decide
example : replay bothSix { sample with data := allB } = none := by decide
example : replay bothSix sample ≠ some [.miss, .bit false, .supported] := by decide

#print axioms guardedValid
#print axioms singlePathOnly
#print axioms sixSimultaneous
#print axioms exactBranchCounts
#print axioms bothValid
#print axioms tight
#print axioms firstBit
#print axioms leakFails
#print axioms resetFails
#print axioms fork
#print axioms forkRisk
#print axioms exampleReceipt
#eval replay bothSix sample
end Lakatos.Examples.Interactive
