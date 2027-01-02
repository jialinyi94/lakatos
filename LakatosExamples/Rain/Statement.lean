import LakatosExamples.Rain.Record

namespace RainStudy.Demo

-- Each equation is checked against the actual rules and the deterministic inputs.
set_option maxRecDepth 8192
set_option maxHeartbeats 800000 in
theorem board_result : board = [(0, 30), (1, 26), (2, 22), (3, 20), (4, 20)] := by
  decide +kernel

theorem forward_result : forwardPath = [(3, false), (4, true)] := by
  unfold forwardPath
  rw [board_result]
  decide +kernel

theorem hint_kept : hintedPath true = [(4, true)] := by decide +kernel
theorem hint_flipped : hintedPath false = [(3, false), (2, false), (4, true)] := by
  decide +kernel

end RainStudy.Demo
