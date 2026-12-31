import Lakatos.Core
import Lakatos.Interaction.Defs

namespace Lakatos

variable {Data Query Reply : Type}

theorem answersFrom_playFrom (m : Protocol Data Query Reply) (d : Data)
    (past : List (Query × Reply)) (a : Analyst Query Reply) :
    answersFrom m d past ((playFrom m d past a).map Prod.fst) =
      some ((playFrom m d past a).map Prod.snd) := by
  induction a generalizing past with
  | stop => rfl
  | ask q next ih =>
    cases h : m.final (m.answer d past q) <;> simp [playFrom, answersFrom, h, ih]

/-- Replaying the queries of any interaction gives the replies it produced. -/
theorem replay_play (m : Protocol Data Query Reply) {d : Data} (a : Analyst Query Reply)
    (ok : m.valid d = true) :
    replay m ⟨d, (play m d a).map Prod.fst⟩ = some ((play m d a).map Prod.snd) := by
  simp only [replay, ok, if_true]
  exact answersFrom_playFrom m d [] a

/-- Once a protocol is proved to meet a guarantee, every interaction with it
has a certificate. The guarantee can be any proposition about replay. -/
theorem certified_play {m : Protocol Data Query Reply}
    {goal : (Record Data Query → Option (List Reply)) → Prop} (valid : goal (replay m))
    {d : Data} (a : Analyst Query Reply) (ok : m.valid d = true) :
    Certified goal (replay m) ⟨d, (play m d a).map Prod.fst⟩ ((play m d a).map Prod.snd) :=
  ⟨valid, replay_play m a ok⟩

end Lakatos
