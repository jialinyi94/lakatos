import Lakatos

/- A protocol whose replies depend on the past. It answers one query, refuses
   the second and then closes. No statistical claim is made. -/
namespace LakatosTest.Budget
open Lakatos

inductive Reply where
  | value (n : Nat)
  | refused
  deriving DecidableEq, Repr

/-- A query is a position in the data. Only the first one is answered. -/
def once : Protocol (List Nat) Nat Reply where
  valid _ := true
  answer d past i := if past.isEmpty then .value (d.getD i 0) else .refused
  final r := r == .refused

def data := [7, 8, 9]

-- The same query gets a different reply the second time.
theorem refusesSecond : replay once ⟨data, [1, 1]⟩ = some [.value 8, .refused] := by decide

theorem forgedSecondFails : replay once ⟨data, [1, 1]⟩ ≠ some [.value 8, .value 8] := by decide

theorem closedAfterRefusal : replay once ⟨data, [1, 1, 1]⟩ = none := by decide

end LakatosTest.Budget
