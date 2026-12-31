/- The reviewer fixes the expected goal,
   plan and input. This theorem type does not establish their provenance. -/
namespace Lakatos

structure Certified {History Report : Type}
    (goal : (History → Option Report) → Prop)
    (plan : History → Option Report) (record : History) (report : Report) : Prop where
  valid : goal plan
  replay : plan record = some report

/-- An executable check of one report, for a rule already proved to meet the goal. -/
def check {History Report : Type} [DecidableEq Report]
    {goal : (History → Option Report) → Prop} {plan : History → Option Report}
    (_valid : goal plan) (record : History) (report : Report) : Bool :=
  decide (plan record = some report)

theorem check_iff {History Report : Type} [DecidableEq Report]
    {goal : (History → Option Report) → Prop} {plan : History → Option Report}
    (valid : goal plan) (record : History) (report : Report) :
    check valid record report = true ↔ Certified goal plan record report := by
  rw [check, decide_eq_true_iff]
  exact ⟨fun h => ⟨valid, h⟩, fun cert => cert.replay⟩

end Lakatos
