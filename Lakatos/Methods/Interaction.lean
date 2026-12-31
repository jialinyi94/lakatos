import Lakatos.Certificate
import Lakatos.Methods.Histories

/- An analyst questions a protected sample and sees only the replies. The
   service closes on first support. A query uses zero-based indices. Comparing
   two unavailable results yields the same answer on every history of the
   prescribed length. -/
namespace Lakatos.Methods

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
  accept : List Bool → Bool → Bool
  retry : Bool

def agreement (data : List Bool) (i j : Nat) := data[i]? == data[j]?

-- This one transition is shared by the public game and offline replay.
def step (m : Protocol) (data : List Bool) : Query → Reply
  | .hint i j => .bit (m.feedback data i j)
  | .verify side =>
    if m.accept data side then .supported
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

-- Support requires the rule to accept some direction, even with retries.
theorem ever_accept {m : Protocol} {d : List Bool} {a : Analyst} (h : ever m d a = true) :
    m.accept d true = true ∨ m.accept d false = true := by
  induction a with
  | stop => simp [ever, play] at h
  | ask q next ih =>
    rw [everAsk] at h
    cases q with
    | hint i j => exact ih _ h
    | verify side =>
      cases w : m.accept d side with
      | true => cases side <;> simp [w]
      | false => cases r : m.retry <;> simp [step, w, r] at h; exact ih _ h

def errors (m : Protocol) (a : Analyst) :=
  (histories m.size).countP fun data => ever m data a

def safe (m : Protocol) : Prop :=
  ∀ a, 20 * errors m a ≤ (histories m.size).length

-- Stronger than a bound on each single analyst. On the *same* data the
-- winning branch may now be chosen after inspecting all branches. Even
-- allowing the selector to see the raw data is safe if this bound holds.
def branchErrors (m : Protocol) (pick : List Bool → Analyst) :=
  (histories m.size).countP fun d => ever m d (pick d)

def simultaneous (m : Protocol) : Prop :=
  ∀ pick, 20 * branchErrors m pick ≤ (histories m.size).length

theorem simultaneousImpliesSafe {m : Protocol} (h : simultaneous m) : safe m :=
  fun a => h (fun _ => a)

-- A common error event covers every branch.
theorem branchErrors_le (m : Protocol) (pick : List Bool → Analyst) :
    branchErrors m pick ≤
      (histories m.size).countP (fun d => m.accept d true || m.accept d false) :=
  List.countP_mono_left fun _ _ h => by simpa using ever_accept h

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

#print axioms simultaneousImpliesSafe
#print axioms replayPlay
#print axioms certifyPlay
#print axioms check_iff
end Lakatos.Methods
