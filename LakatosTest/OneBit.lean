import Lakatos

namespace LakatosTest.OneBit
open Lakatos ResearchGame

/- X and U are independent fair bits, so expectations are sums divided by four.
The analyst sees one bit, then stops for a payoff of 1 or continues for 2X. From
time one onward X is revealed. Seeing U or X first gives a bit with the same
distribution, but only X says whether to continue. -/
abbrev World := Bool × Bool

def game (y : World → Bool) : ResearchGame World Bool Bool :=
  fun n => ⟨fun p => if n = 0 then y p.1 else p.1.1, measurable_of_finite _⟩

def follow : Analyst Bool Bool :=
  fun n => ⟨fun h => h (Fin.last n), measurable_pi_apply _⟩

def score (x continueNow : Bool) : Nat :=
  if continueNow then (if x then 2 else 0) else 1

def sum4 (y : World → Bool) (a : Analyst Bool Bool) : Nat :=
  let pay := fun x u => score x (action (game y) a 0 (x,u))
  pay false false + pay true false + pay false true + pay true true

/-- All stopping decisions have expected payoff one with the independent bit. -/
theorem hidden (a : Analyst Bool Bool) : sum4 Prod.snd a = 4 := by
  let f := fun b => (a 0).val (fun _ => b)
  change score false (f false) + score true (f false) +
    score false (f true) + score true (f true) = 4
  cases h : f false <;> cases k : f true <;> decide

/-- With the outcome bit, stopping on zero and continuing on one pays 3/2. -/
theorem disclosed : sum4 Prod.fst follow = 6 := by decide

/-- The two feedback bits have exactly the same marginal counts. -/
theorem same_counts :
    [(false,false),(true,false),(false,true),(true,true)].countP Prod.fst = 2 ∧
    [(false,false),(true,false),(false,true),(true,true)].countP Prod.snd = 2 :=
  by decide

end LakatosTest.OneBit
