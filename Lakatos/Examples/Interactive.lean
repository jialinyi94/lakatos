import Lakatos.Certificate
import Lakatos.Examples.Histories

/- A fixed protected sample of independent fair bits under the null.
   The investigator sees only replies. The service closes on first support.
   A query uses zero-based indices. Comparing two unavailable results yields
   the same answer on every history of the prescribed length. -/
namespace Lakatos.Examples.Interactive

inductive Query where
  | hint (i j : Nat)
  | verify (side : Bool)
  deriving Repr

inductive Reply where
  | bit (value : Bool)
  | miss
  | supported
  | closed
  deriving Repr, DecidableEq

structure Protocol where
  size : Nat
  feedback : List Bool → Nat → Nat → Bool
  retry : Bool

def agreement (data : List Bool) (i j : Nat) := data[i]? == data[j]?
def first (data : List Bool) (_ _ : Nat) := data.headD false

def guarded : Protocol := ⟨5, agreement, false⟩
def leaked : Protocol := ⟨5, first, false⟩
def resetFive : Protocol := ⟨5, agreement, true⟩
def bothSix : Protocol := ⟨6, agreement, true⟩

-- This one transition is shared by the public game and offline replay.
def step (m : Protocol) (data : List Bool) : Query → Reply
  | .hint i j => .bit (m.feedback data i j)
  | .verify side =>
    if data = List.replicate m.size side then .supported
    else if m.retry then .miss else .closed

-- Arbitrary finite decision trees, including early stops. The continuation
-- after a miss can ask more questions or submit another verification.
inductive Analyst where
  | stop
  | ask (q : Query) (next : Reply → Analyst)

def play (m : Protocol) (data : List Bool) : Analyst → List (Query × Reply)
  | .stop => []
  | .ask q next =>
    let r := step m data q
    (q, r) :: match r with
      | .supported | .closed => []
      | _ => play m data (next r)

def ever (m : Protocol) (data : List Bool) (a : Analyst) : Bool :=
  (play m data a).any (fun event => event.2 == .supported)

theorem everAsk (m : Protocol) (d : List Bool) (q : Query) (k : Reply → Analyst) :
    ever m d (.ask q k) = match step m d q with
      | .supported => true
      | .closed => false
      | r => ever m d (k r) := by
  cases h : step m d q <;> simp only [ever, play, h] <;> rfl

def errors (m : Protocol) (a : Analyst) :=
  (histories m.size).countP fun data => ever m data a

def safe (m : Protocol) : Prop :=
  ∀ a, 20 * errors m a ≤ (histories m.size).length

-- Any accepted path lies in the same two-element set, even with retries.
theorem extreme (m : Protocol) (d : List Bool) (a : Analyst) :
    ever m d a = true →
      d = List.replicate m.size true ∨ d = List.replicate m.size false := by
  induction a with
  | stop => simp [ever, play]
  | ask q next ih =>
    cases q with
    | hint i j => rw [everAsk]; exact ih (.bit (m.feedback d i j))
    | verify side =>
      by_cases h : d = List.replicate m.size side
      · cases side <;> simp [h]
      · by_cases r : m.retry = true
        · simpa [everAsk, step, h, r] using ih .miss
        · simp [everAsk, step, h, r]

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
    | verify side => cases side <;> simp [everAsk, step, guarded, allA, allB]

theorem guardedBound (a : Analyst) : errors guarded a ≤ 1 := by
  have count (x : List Bool) (absent : ∀ d, ever guarded d a = true → d = x)
      (one : (histories 5).countP (· == x) = 1) : errors guarded a ≤ 1 := by
    rw [← one]
    exact List.countP_mono_left fun d _ e => beq_iff_eq.mpr (absent d e)
  rcases cannotSeparate a with ha | hb
  · apply count allB _ (by decide)
    intro d e
    exact (extreme guarded d a e).resolve_left (by intro eq; subst d; simp_all [allA, guarded])
  · apply count allA _ (by decide)
    intro d e
    exact (extreme guarded d a e).resolve_right (by intro eq; subst d; simp_all [allB, guarded])

theorem guardedValid : safe guarded :=
  fun a => Nat.le_trans (Nat.mul_le_mul_left 20 (guardedBound a)) (by decide)

-- Stronger than a bound on each single analyst. On the *same* data the
-- winning branch may now be chosen after inspecting all branches. Even
-- allowing the selector to see the raw data is safe if this bound holds.
def branchErrors (m : Protocol) (pick : List Bool → Analyst) :=
  (histories m.size).countP fun d => ever m d (pick d)

def simultaneous (m : Protocol) : Prop :=
  ∀ pick, 20 * branchErrors m pick ≤ (histories m.size).length

theorem simultaneousImpliesSafe {m : Protocol} (h : simultaneous m) : safe m :=
  fun a => h (fun _ => a)

theorem eitherBound (m : Protocol) (pick : List Bool → Analyst) :
    branchErrors m pick ≤ (histories m.size).countP
      (fun d => d == List.replicate m.size true || d == List.replicate m.size false) := by
  apply List.countP_mono_left
  intro d _ e
  rcases extreme m d (pick d) e with h | h <;> simp [h]

-- A common error event covers the entire family, regardless of how the
-- questions are interleaved or which branch is reported. Same fixed sample.
theorem sixSimultaneous (m : Protocol) (size : m.size = 6) : simultaneous m := by
  intro pick
  apply Nat.le_trans (Nat.mul_le_mul_left 20 (eitherBound m pick))
  rw [size]
  decide

theorem bothValid : safe bothSix :=
  simultaneousImpliesSafe (sixSimultaneous bothSix rfl)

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

-- A trace records only the actual requests, never the investigator's code.
structure Record where
  data : List Bool
  queries : List Query

def answerLog (m : Protocol) (d : List Bool) : List Query → Option (List Reply)
  | [] => some []
  | q :: qs =>
    let r := step m d q
    match r with
    | .supported | .closed => if qs.isEmpty then some [r] else none
    | _ => (answerLog m d qs).map (r :: ·)

def replay (m : Protocol) (r : Record) : Option (List Reply) :=
  if r.data.length = m.size then answerLog m r.data r.queries else none

theorem replayPlay (m : Protocol) (d : List Bool) (a : Analyst) (len : d.length = m.size) :
    replay m ⟨d, (play m d a).map Prod.fst⟩ = some ((play m d a).map Prod.snd) := by
  simp only [replay, len, if_true]
  induction a with
  | stop => rfl
  | ask q next ih =>
    cases h : step m d q <;> simp [play, answerLog, h, ih]

def goal (m : Protocol) (f : Record → Option (List Reply)) : Prop :=
  f = replay m ∧ safe m

-- One mechanism proof covers every allowed analyst. Replay requires only
-- their actual queries, with no counterfactual branches or AI source code.
theorem certifyPlay {m : Protocol} (valid : safe m)
    (d : List Bool) (a : Analyst) (len : d.length = m.size) :
    Certified (goal m) (replay m) ⟨d, (play m d a).map Prod.fst⟩
      ((play m d a).map Prod.snd) :=
  ⟨⟨rfl, valid⟩, replayPlay m d a len⟩

-- A private, stateless check for this example. The reviewer supplies the
-- approved protocol and its proof. The host supplies the complete prefix.
def check {m : Protocol} (_valid : safe m) (record : Record) (replies : List Reply) : Bool :=
  decide (replay m record = some replies)

theorem check_iff {m : Protocol} (valid : safe m) (record : Record) (replies : List Reply) :
    check valid record replies = true ↔ Certified (goal m) (replay m) record replies := by
  rw [check, decide_eq_true_iff]
  exact ⟨fun h => ⟨⟨rfl, valid⟩, h⟩, fun cert => cert.replay⟩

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
#print axioms simultaneousImpliesSafe
#print axioms exactBranchCounts
#print axioms bothValid
#print axioms tight
#print axioms firstBit
#print axioms leakFails
#print axioms resetFails
#print axioms replayPlay
#print axioms certifyPlay
#print axioms check_iff
#print axioms fork
#print axioms forkRisk
#print axioms exampleReceipt
#eval replay bothSix sample
end Lakatos.Examples.Interactive
