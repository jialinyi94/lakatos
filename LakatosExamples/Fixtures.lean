import Lakatos.Mechanisms.RandomizedResponse
import Lakatos.Sequential.Wealth

/- Data and scoring rules shared by the demo host and its independent checks. -/
namespace LakatosExamples
open Lakatos MeasureTheory
namespace Trials

abbrev World := Bool × Bool

def winner (w : World) (trial : Bool) : Bool := if trial then w.2 else w.1

/-- The rule behind this game. It reads the two trials but not the coins. -/
def rule : ResearchGame World (Bool × Bool) Bool :=
  Mechanisms.respondRule (fun q w => winner w q) (measurable_of_finite _)

end Trials

namespace Disclosure

abbrev World := Fin 32

def odd (w : World) : Bool := w.val % 2 = 1

/-- The worlds where some claim is wrong. -/
def risky : Set World := {0, 1}

theorem odd_measurable : Measurable odd := measurable_of_finite _
theorem risky_measurable : MeasurableSet risky := (Set.to_countable _).measurableSet

end Disclosure

/-- Squared error of a probability forecast. -/
def brier (p : Fraction) (o : Bool) : Fraction :=
  ⟨(p.val - if o then 1 else 0) ^ 2, by
    have := p.2; split <;> constructor <;> nlinarith⟩

end LakatosExamples
