/- The reviewer fixes the expected goal,
   plan and input. This theorem type does not establish their provenance. -/
namespace Lakatos

structure Certified {History Report : Type}
    (goal : (History → Option Report) → Prop)
    (plan : History → Option Report) (record : History) (report : Report) : Prop where
  valid : goal plan
  replay : plan record = some report

end Lakatos
