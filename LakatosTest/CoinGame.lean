import Lakatos
import LakatosTest.FairCoin

/- A test protocol. The data are the winners of a series of trials. A query
   asks for a hint about two trials, numbered from zero, or tests whether one
   side is supported. The interaction ends on first support. -/
namespace LakatosTest
open Lakatos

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

structure Game where
  size : Nat
  feedback : List Bool → Nat → Nat → Bool
  accept : List Bool → Bool → Bool
  retry : Bool

-- Two unavailable results compare equal on every history of the same length.
def agreement (data : List Bool) (i j : Nat) := data[i]? == data[j]?

def step (m : Game) (data : List Bool) : Query → Reply
  | .hint i j => .bit (m.feedback data i j)
  | .verify side =>
    if m.accept data side then .supported
    else if m.retry then .miss else .closed

def Game.protocol (m : Game) : Protocol (List Bool) Query Reply where
  valid d := d.length == m.size
  answer d _ := step m d
  final r := r == .supported || r == .closed

abbrev Tester := Analyst Query Reply

-- Replies in this game ignore the past.
theorem playFrom_past (m : Game) (d : List Bool) (p p' : List (Query × Reply)) (a : Tester) :
    playFrom m.protocol d p a = playFrom m.protocol d p' a := by
  induction a generalizing p p' with
  | stop => rfl
  | ask q next ih =>
    simp only [playFrom]
    rw [show m.protocol.answer d p q = m.protocol.answer d p' q from rfl, ih _ _ (p' ++ _)]

def ever (m : Game) (data : List Bool) (a : Tester) : Bool :=
  (play m.protocol data a).any (fun event => event.2 == .supported)

theorem everAsk (m : Game) (d : List Bool) (q : Query) (k : Reply → Tester) :
    ever m d (.ask q k) = match step m d q with
      | .supported => true
      | .closed => false
      | r => ever m d (k r) := by
  have next (r) : playFrom m.protocol d [(q, r)] (k r) = play m.protocol d (k r) :=
    playFrom_past ..
  rw [ever, play, playFrom]
  cases h : step m d q <;> simp_all [ever, Game.protocol]

-- Support requires the rule to accept some direction, even with retries.
theorem ever_accept {m : Game} {d : List Bool} {a : Tester} (h : ever m d a = true) :
    m.accept d true = true ∨ m.accept d false = true := by
  induction a with
  | stop => simp [ever, play, playFrom] at h
  | ask q next ih =>
    rw [everAsk] at h
    cases q with
    | hint i j => exact ih _ h
    | verify side =>
      cases w : m.accept d side with
      | true => cases side <;> simp [w]
      | false => cases r : m.retry <;> simp [step, w, r] at h; exact ih _ h

def errors (m : Game) (a : Tester) :=
  (histories m.size).countP fun data => ever m data a

def safe (m : Game) : Prop :=
  ∀ a, 20 * errors m a ≤ (histories m.size).length

-- Stronger than a bound on each single analyst. On the *same* data the
-- winning branch may now be chosen after inspecting all branches. Even
-- allowing the selector to see the raw data is safe if this bound holds.
def branchErrors (m : Game) (pick : List Bool → Tester) :=
  (histories m.size).countP fun d => ever m d (pick d)

def simultaneous (m : Game) : Prop :=
  ∀ pick, 20 * branchErrors m pick ≤ (histories m.size).length

theorem simultaneousImpliesSafe {m : Game} (h : simultaneous m) : safe m :=
  fun a => h (fun _ => a)

-- A common error event covers every branch.
theorem branchErrors_le (m : Game) (pick : List Bool → Tester) :
    branchErrors m pick ≤
      (histories m.size).countP (fun d => m.accept d true || m.accept d false) :=
  List.countP_mono_left fun _ _ h => by simpa using ever_accept h

def goal (m : Game) (f : Record (List Bool) Query → Option (List Reply)) : Prop :=
  f = replay m.protocol ∧ safe m

theorem goal_replay {m : Game} (valid : safe m) : goal m (replay m.protocol) := ⟨rfl, valid⟩

#print axioms simultaneousImpliesSafe
end LakatosTest
