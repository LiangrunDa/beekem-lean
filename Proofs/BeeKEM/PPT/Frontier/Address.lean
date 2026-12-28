module

public import Proofs.BeeKEM.PPT.Frontier.Codec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Source

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.Meter (Generator)

def position {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    Source (fun z ↦ Oracle.RandomBits.position (n z)) where
  code _ x := encNat x
  size := binary_max' (unary_to_binary.comp hn) (.const 1)
  read x := encNat x.2
  time := (ComputableInPolyTime.snd encUnary encNat).of_enc_eq fun _ ↦ rfl
  value _ _ := rfl

def address {Q h : ℕ → ℕ} (hq : ComputableInPolyTime Q encUnary encNat)
    (hh : ComputableInPolyTime h encUnary encUnary) :
    Source (fun z ↦ Oracle.RandomBits.address (Q z) (h z)) where
  code _ x := frame (encNat x.1, encNat x.2)
  size := by
    have stride := binary_mul' (.const 2) (unary_to_binary.comp hh)
    apply (binary_max' (binary_mul' hq stride) (.const 1)).of_enc_eq
    intro z
    congr 1
    unfold Oracle.RandomBits.address
    split
    · rename_i hz
      rcases hz with hz | hz <;> simp [hz]
    · have pos : 1 ≤ Q z * (2 * h z) := Nat.mul_pos (by omega) (by omega)
      exact (max_eq_left pos).symm
  read x := frame (encNat (x.2 / (2 * h x.1)), encNat (x.2 % (2 * h x.1)))
  time := by
    have index := ComputableInPolyTime.snd encUnary encNat
    have stride := (binary_mul' (.const 2) (unary_to_binary.comp hh)).comp
      (ComputableInPolyTime.fst encUnary encNat)
    exact ((binary_div' index stride).prod (binary_mod' index stride)).of_enc_eq fun _ ↦ rfl
  value := by
    intro z
    unfold Oracle.RandomBits.address
    by_cases hz : Q z = 0 ∨ h z = 0
    · rw [dite_eq_left hz]
      intro i
      simp [Generator.get]
    · rw [dite_eq_right hz]
      exact fun _ ↦ rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Source
