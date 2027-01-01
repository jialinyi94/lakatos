import Lakatos.Mechanisms.Thresholdout.Execution

namespace LakatosTest.ThresholdoutExact
open Lakatos.Mechanisms.Thresholdout

/-- All ten rows score zero. Queries one and three hit the noisy threshold
exactly. Only questions two and four spend budget. The last is refused. -/
def recorded : Fin 6 → Reply :=
  (rule (fun _ : ℚ × Unit => 0) id (1/10) 2 (1/10)).along
    ((fun _ : Fin 10 => ()), ![(1/5, 1, 0, 0, 0), (1/5, 0, -1, 1, 2),
      (3/10, 0, 0, 0, 0), (1, 0, 0, -1, 0), (0, 0, 0, 0, 0)])

theorem replies :
    recorded = ![.inl (), .inr (1/5), .inr (1/10), .inr (3/10), .inr (-1/10), .inl ()] := by
  decide +kernel

#guard recorded = ![.inl (), .inr (1/5), .inr (1/10), .inr (3/10), .inr (-1/10), .inl ()]

end LakatosTest.ThresholdoutExact
