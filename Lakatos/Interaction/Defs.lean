/- An analyst questions data and sees only the replies. Nothing here assumes
   a probability model or a statistical method. -/
namespace Lakatos

/-- The rules of an interaction. `valid` says which data are well formed.
`answer` gives the reply to a query from the data and the earlier queries and
replies, oldest first. `final` says which replies end the interaction. -/
structure Protocol (Data Query Reply : Type) where
  valid : Data → Bool
  answer : Data → List (Query × Reply) → Query → Reply
  final : Reply → Bool

/-- A well-founded decision tree, so every play is finite. Each query may
depend on all earlier replies, and the analyst may stop at any point. -/
inductive Analyst (Query Reply : Type) where
  | stop
  | ask (q : Query) (next : Reply → Analyst Query Reply)

variable {Data Query Reply : Type}

/-- The queries and replies that follow a given past. The past is trusted: it
must come from this protocol and must not contain a final reply. -/
def playFrom (m : Protocol Data Query Reply) (d : Data) (past : List (Query × Reply)) :
    Analyst Query Reply → List (Query × Reply)
  | .stop => []
  | .ask q next =>
    let r := m.answer d past q
    (q, r) :: if m.final r then [] else playFrom m d (past ++ [(q, r)]) (next r)

/-- The queries an analyst makes and the replies they receive. -/
def play (m : Protocol Data Query Reply) (d : Data) (a : Analyst Query Reply) :
    List (Query × Reply) :=
  playFrom m d [] a

/-- What a reviewer needs to reproduce the replies. It holds the queries that
were made, never the analyst's code or the reported replies. -/
structure Record (Data Query : Type) where
  data : Data
  queries : List Query

/-- Replies to the queries that follow a given past, or `none` if one of these
queries follows a final reply. The past is trusted, as in `playFrom`, and is not
checked. To check a complete record, use `replay`. -/
def answersFrom (m : Protocol Data Query Reply) (d : Data) (past : List (Query × Reply)) :
    List Query → Option (List Reply)
  | [] => some []
  | q :: qs =>
    let r := m.answer d past q
    if m.final r then (if qs.isEmpty then some [r] else none)
    else (answersFrom m d (past ++ [(q, r)]) qs).map (r :: ·)

/-- Reproduce the replies from a record. Invalid data give `none`. Earlier
replies are recomputed, never taken from the report under review. -/
def replay (m : Protocol Data Query Reply) (h : Record Data Query) : Option (List Reply) :=
  if m.valid h.data then answersFrom m h.data [] h.queries else none

end Lakatos
