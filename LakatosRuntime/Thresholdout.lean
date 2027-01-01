import Lakatos.Mechanisms.Thresholdout.Exact
import Lakatos.Privacy.ByteSampler

/- Optional input source. Each call to getRandomBytes must supply fresh
independent uniform bytes. Never truncate the loop or reuse a previous block. -/
namespace LakatosRuntime.Thresholdout
open Lakatos.ByteSampler Lakatos.Mechanisms.Thresholdout

private def countDraw (c : Byte) (d : ℕ) [NeZero d] : IO ℕ := do
  let mut k := 0
  repeat
    let bytes ← IO.getRandomBytes d.toUSize
    if h : bytes.size = d then
      let block : Block d := fun i =>
        let byte := bytes[i.val]'(h.symm ▸ i.isLt)
        ⟨byte.toNat, byte.toNat_lt⟩
      if !keep c block then return k
      k := k + 1
    else
      throw (IO.userError "Incomplete random block")
  throw (IO.userError "No geometric draw")

private def signedDraw (c : Byte) (d : ℕ) [NeZero d] : IO ℤ := do
  return difference (← countDraw c d) (← countDraw c d)

/-- Draw all private counts before consulting the table. Round zero also
supplies the initial threshold. The unused first field is zero thereafter. -/
def input (c : Byte) (round : ℕ) : IO Packet := do
  let start ← if round = 0 then signedDraw c 2 else pure 0
  return (start, ← signedDraw c 1, ← signedDraw c 4, ← signedDraw c 2)

end LakatosRuntime.Thresholdout
