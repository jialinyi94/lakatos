import LakatosTest.SignTest

/- A fixed protected sample of independent fair bits under the null. -/
namespace LakatosTest.Interactive
open Lakatos

def first (data : List Bool) (_ _ : Nat) := data.headD false

-- With n = k, support requires one side to win every trial.
def guarded : Game := paired 5 5
def leaked : Game := { guarded with feedback := first }
def resetFive : Game := { guarded with retry := true }
def bothSix : Game := { paired 6 6 with retry := true }

theorem guardedValid : safe guarded := paired_safe (by decide) (by decide)

def allB := List.replicate 5 false

-- A common error event covers the entire family, regardless of how the
-- questions are interleaved or which branch is reported. Same fixed sample.
theorem sixSimultaneous (m : Game) (size : m.size = 6) (rule : m.accept = (paired 6 6).accept) :
    simultaneous m := by
  intro pick
  apply Nat.le_trans (Nat.mul_le_mul_left 20 (branchErrors_le m pick))
  rw [size, rule]
  decide

theorem bothValid : safe bothSix :=
  simultaneousImpliesSafe (sixSimultaneous bothSix rfl rfl)

def tryA : Tester := .ask (.verify true) fun _ => .stop
def followHint : Tester := .ask (.hint 0 1) fun
  | .bit side => .ask (.verify side) fun _ => .stop
  | _ => .stop
def tryBoth : Tester := .ask (.verify true) fun _ => .ask (.verify false) fun _ => .stop

-- A chooser that reports A's branch if successful, otherwise B's.
def selectBranch (m : Game) (d : List Bool) : Tester :=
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
    check (goal_replay guardedValid) ⟨allB, [.hint 0 1, .verify true]⟩ [.bit true, .closed] = true ∧
    check (goal_replay guardedValid) ⟨allB, [.hint 0 1, .verify false]⟩ [.bit true, .supported] = true ∧
    check (goal_replay guardedValid) ⟨allB, [.hint 0 1, .verify true, .verify false]⟩
      [.bit true, .closed, .supported] = false := by decide

theorem forkRisk :
    (histories 5).countP (fun d =>
      check (goal_replay guardedValid) ⟨d, [.hint 0 1, .verify true]⟩ [.bit true, .supported] ||
      check (goal_replay guardedValid) ⟨d, [.hint 0 1, .verify false]⟩ [.bit true, .supported]) = 2 := by
  decide

def sample : Record (List Bool) Query := ⟨List.replicate 6 false, [.verify true, .hint 0 1, .verify false]⟩
theorem exampleReceipt :
    Certified (goal bothSix) (replay bothSix.protocol) sample [.miss, .bit true, .supported] :=
  ⟨goal_replay bothValid, by decide⟩

example : replay guarded.protocol ⟨allB, [.verify true, .verify false]⟩ = none := by decide
example : replay bothSix.protocol { sample with data := allB } = none := by decide
example : replay bothSix.protocol sample ≠ some [.miss, .bit false, .supported] := by decide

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
#eval replay bothSix.protocol sample
end LakatosTest.Interactive
