import Lean.Data.Json
import Mathlib.Data.Rat.Defs

namespace LakatosExamples
open Lean

-- Encode an empty answer as null. Payloads here are booleans or rational pairs.
scoped instance {Y : Type} [ToJson Y] : ToJson (Unit ⊕ Y) :=
  ⟨fun y => toJson (y.elim (fun _ => none) some)⟩

scoped instance {Y : Type} [FromJson Y] : FromJson (Unit ⊕ Y) :=
  ⟨fun j => (fromJson? (α := Option Y) j).map (fun b => b.elim (.inl ()) .inr)⟩

scoped instance : ToJson ℚ := ⟨fun x => toJson (x.num, x.den)⟩

scoped instance : FromJson ℚ where
  fromJson? j := do
    let (n,d) ← fromJson? (α := Int × Nat) j
    if h : d = 0 then throw "Zero denominator" else return Rat.normalize n d h

end LakatosExamples
