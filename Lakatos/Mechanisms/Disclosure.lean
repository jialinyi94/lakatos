import Lakatos.Selection.Disclosure
import Lakatos.Mechanisms.RandomizedResponse

/- A single disclosure with a private coin. The source of that coin belongs to the host. -/
namespace Lakatos.Mechanisms.Disclosure
open MeasureTheory ProbabilityTheory Selection
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {t : Ω → Bool} {R : Set Ω}
  [DecidablePred (· ∈ R)] (ht : Measurable t) (hR : MeasurableSet R)

/-- Reveal the fact off the risk set. On the risk set use only the first coin.
Repeating a request can never obtain another draw. -/
def rule : ResearchGame Ω (Unit × Bool) Bool
  | 0 => ⟨fun _ => false, measurable_const⟩
  | n+1 => ⟨fun a => if a.1 ∈ R then respond (t a.1) (a.2 0).2 else t a.1, by
      have coin : Measurable fun a : Ω × (Fin (n+1) → Unit × Bool) => (a.2 0).2 :=
        measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)
      exact Measurable.ite (measurable_fst hR)
        ((measurable_of_finite fun b : Bool × Bool => respond b.1 b.2).comp
          ((ht.comp measurable_fst).prodMk coin)) (ht.comp measurable_fst)⟩

/-- At each world the first reply has exactly the law in the optimality theorem
when the private coin has probability p of being true. -/
theorem rule_law {p : ℝ≥0∞} (hp : p ≤ 1) (w : Ω) :
    (answer p true).map (fun b => (rule ht hR 1).val (w, fun _ => ((), b))) =
      disclose ht hR p w := by
  rw [answer, Measure.map_add _ _ (measurable_of_finite _), Measure.map_smul,
    Measure.map_smul, Measure.map_dirac, Measure.map_dirac, disclose]
  simp only [Kernel.piecewise_apply]
  by_cases hw : w ∈ R
  · simp [rule, hw, respond, answer]
  · simp [rule, hw, Kernel.deterministic_apply, ← add_smul, add_tsub_cancel_of_le hp]

end Lakatos.Mechanisms.Disclosure
