import LakatosExamples.Rain.Validity
import LakatosExamples.Environments

namespace RainStudy
open Lakatos LakatosExamples.Rain

-- Deterministic fixtures illustrate paths. They do not establish the sampling laws.
namespace Demo

/-- Propose one threshold per observed feature bin. Score them in order using
the same leaderboard as the local demo. The scores are hundredths of loss. -/
def board : List (ℕ × ℕ) :=
  let training : Fin 5 → Row := ![(0, true), (1, false), (2, true), (3, true), (4, false)]
  let proposal := fun i => (training i).1
  let scores := (LakatosExamples.ladder "").rule.along (n := 5)
    (table, fun i => (proposal i, ()))
  List.ofFn fun i : Fin 5 => (proposal i, scores i.succ)

/-- Try the first nominee reaching 20, then the next tied nominee if it fails.
Each new panel has a specified number of rainy cases in a single feature bin. -/
def forwardPath : List (ℕ × Bool) :=
  let panel := fun bin rainy (i : Fin 1100) =>
    if i.val < rainy then (bin, true) else (5, false)
  let tied := board.filter (fun row => row.2 == 20)
  match tied with
  | (a, _) :: (b, _) :: _ =>
    if test a (panel 2 107) then [(a, true)]
    else [(a, false), (b, test b (panel 3 109))]
  | _ => []

/-- Does threshold 4 make more correct predictions than 3? -/
def diagnostic (u : U) : Bool :=
  decide ((∑ i, hit 4 (u i)) > ∑ i, hit 3 (u i))

/-- Try the suggested model, then 2, then the other model.
The analyst cannot see the diagnostic's coin. -/
def proposals : Analyst ℕ (Bool ⊕ Bool) := fun i =>
  let pick := fun b : Bool =>
    if i = 0 then (if b then 4 else 3) else if i = 1 then 2 else (if b then 3 else 4)
  let readBit : Bool ⊕ Bool → Bool := Sum.elim id (fun _ => false)
  have read : Measurable readBit := measurable_id.sumElim measurable_const
  ⟨fun history => pick (readBit (history 0)),
    (measurable_of_finite pick).comp (read.comp (measurable_pi_apply 0))⟩

/-- Force both values of the hidden coin for illustration. End at the first pass. -/
def hintedPath (keep : Bool) : List (ℕ × Bool) :=
  let G := hinted 3 diagnostic (data := Prod.fst) measurable_fst
    (coin := Prod.snd) measurable_snd
  let w := (table, keep)
  Id.run do
    let mut trace := []
    for n in [:3] do
      let pass := decide (G.signal proposals (n+1) w = .inr true)
      trace := (G.action proposals n w, pass) :: trace
      if pass then break
    return trace.reverse

end Demo
end RainStudy
