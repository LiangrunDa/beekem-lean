module

public import Proofs.BeeKEM.PPT.Frontier.Batch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Flex.Machine (Address Target target)

def selectLayer (Q h : Nat → Nat) : Nat × Word → Bool × Nat × Bool × Nat :=
  fun x ↦
    let a := (Decoder.pair Decoder.nat Decoder.nat).decode x.2
    if decide (a.1 < Q x.1) && decide (a.2 < 2 * h x.1) then
      let side := decide (a.2 < h x.1)
      (true, a.1, side, min (h x.1) (if side then a.2 else a.2 - h x.1))
    else (false, 0, false, 0)

variable {Q h : Nat → Nat} {z : Nat} {a : Address}

private theorem selection (Q h : Nat → Nat) (z : Nat) (a : Address) :
    selectLayer Q h (z, frame (encNat a.1, encNat a.2)) =
      match target (Q z) (h z) a with
      | some t => (true, t.index.val, t.branch, t.layer.val)
      | none => (false, 0, false, 0) := by
  have read : (Decoder.pair Decoder.nat Decoder.nat).decode (frame (encNat a.1, encNat a.2)) = a :=
    (Decoder.pair Decoder.nat Decoder.nat).decode_enc a
  simp only [selectLayer, read]
  by_cases row : a.1 < Q z
  · by_cases col : a.2 < 2 * h z
    · by_cases side : a.2 < h z
      · simp [target, row, col, side, min_eq_right side.le]
      · have back : a.2 - h z ≤ h z := by omega
        simp [target, row, col, side, min_eq_right back]
    · simp [target, row, col]
  · simp [target, row]

theorem selectLayer_some {t : Target (Q z) (h z)} (hit : target (Q z) (h z) a = some t) :
    selectLayer Q h (z, frame (encNat a.1, encNat a.2)) =
      (true, t.index.val, t.branch, t.layer.val) := by
  rw [selection, hit]

theorem selectLayer_none (miss : target (Q z) (h z) a = none) :
    selectLayer Q h (z, frame (encNat a.1, encNat a.2)) = (false, 0, false, 0) := by
  rw [selection, miss]

theorem selectLayer_time (pos : ComputableInPolyTime Q encUnary encNat)
    (ht : ComputableInPolyTime h encUnary encUnary) :
    ComputableInPolyTime (selectLayer Q h) (encProd encUnary encBits)
      (encProd encBool (encProd encNat (encProd encBool encUnary))) := by
  have param := ComputableInPolyTime.fst encUnary encBits
  have addr := (Decoder.pair Decoder.nat Decoder.nat).computableInPolyTime.comp
    (ComputableInPolyTime.snd encUnary encBits)
  have height := ht.comp param
  have binary := unary_to_binary.comp height
  have row := binary_lt' addr.fst' (pos.comp param)
  have col := binary_lt' addr.snd' (binary_mul' (.const 2) binary)
  have side := binary_lt' addr.snd' binary
  have layer := binary_min_unary' height (side.ite addr.snd' (binary_sub' addr.snd' binary))
  exact (bool_and.comp (row.prod col)).ite
    ((const true).prod (addr.fst'.prod (side.prod layer))) (.const (false, 0, false, 0))

end Proofs.BeeKEM.Security.PPT.Frontier
