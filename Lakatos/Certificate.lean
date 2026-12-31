/- The reviewer fixes the expected goal,
   plan and input. This theorem type does not establish their provenance. -/
namespace Lakatos

structure Certified {History Report : Type}
    (goal : (History → Option Report) → Prop)
    (plan : History → Option Report) (record : History) (report : Report) : Prop where
  valid : goal plan
  replay : plan record = some report

end Lakatos

/- A small *library example*. Under the specified null the five independent
   paired outcomes have no ties and all 32 ordered histories are equiprobable.
   true means A wins the pair. One preselected direction versus choosing the
   winner after observing all five outcomes. No population effect is estimated. -/
namespace Lakatos.FivePairs

inductive Verdict where
  | favorA | favorB | inconclusive
  deriving DecidableEq, Repr

abbrev Plan := List Bool → Option Verdict

def histories : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (histories n).flatMap fun h => [true :: h, false :: h]

def test (allowB : Bool) : Plan := fun h =>
  if h.length != 5 then none
  else if h.all id then some .favorA
  else if allowB && h.all (!·) then some .favorB
  else some .inconclusive

def fixedA := test false
def eitherWinner := test true

def alarms (plan : Plan) : Nat :=
  ((histories 5).filter fun h =>
    match plan h with
    | some .favorA | some .favorB => true
    | _ => false).length

def level05 (plan : Plan) : Prop := 20 * alarms plan ≤ (histories 5).length
def observed := [true, true, true, true, true]

theorem counts : (histories 5).length = 32 ∧ (histories 5).Nodup ∧
    alarms fixedA = 1 ∧ alarms eitherWinner = 2 := by decide

theorem fixedValid : level05 fixedA := by unfold level05; decide

theorem supported : Certified level05 fixedA observed .favorA :=
  ⟨fixedValid, by decide⟩

theorem insufficient : Certified level05 fixedA [true, true, false, true, true] .inconclusive :=
  ⟨fixedValid, by decide⟩

theorem identicalOutput : eitherWinner observed = fixedA observed := by decide

theorem selectedFails : ¬ Certified level05 eitherWinner observed .favorA := by
  intro cert
  have invalid : ¬ level05 eitherWinner := by unfold level05; decide
  exact invalid cert.valid

theorem incompleteFails (r : Verdict) : ¬ Certified level05 fixedA [true, true] r := by
  intro cert
  have bad : (none : Option Verdict) = some r := cert.replay
  contradiction

theorem changedReportFails : ¬ Certified level05 fixedA observed .favorB := by
  intro cert
  have bad : some Verdict.favorA = some Verdict.favorB := cert.replay
  contradiction

#print axioms counts
#print axioms fixedValid
#print axioms supported
#print axioms insufficient
#print axioms identicalOutput
#print axioms selectedFails
#print axioms incompleteFails
#print axioms changedReportFails
end Lakatos.FivePairs
