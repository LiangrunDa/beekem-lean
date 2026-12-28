module

public import Proofs.BeeKEMVariants.D1.Wire.CodecWidth

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT

theorem twice (n : ℕ) : n <<< 1 = 2*n := by
  rw [Nat.shiftLeft_eq,pow_one,Nat.mul_comm]

theorem send_step (n : ℕ) (t : Word) :
    sendNumber n t =
      if n = 0 then ⟨false::t,3⟩ else
        let a := sendNumber (n >>> 1) t
        ⟨true :: n.testBit 0 :: a.val,a.ticks+10⟩ := by
  rw [sendNumber,Nat.shiftRight_one]
  split <;> rfl

theorem read_step (x : Bool) (t : Word) :
    readNumber (true::x::t) =
      let a := readNumber t
      ⟨((a.val.1 <<< 1)+x.toNat,a.val.2),a.ticks+10⟩ := by
  simp only [readNumber,Nat.bit_val,twice]

theorem bit_range (n : ℕ) :
    n >>> 1 ≤ n ∧ (n >>> 1) <<< 1 ≤ n ∧
      ((n >>> 1) <<< 1)+(n.testBit 0).toNat = n := by
  have e := Nat.bit_bodd_div2 n
  rw [Nat.div2_val,Nat.bit_val] at e
  rw [Nat.shiftRight_one,twice]
  exact ⟨by omega,by omega,e⟩

def advance (x z : ℕ) := if x >>> 1 = z then z else x

theorem advance_eq (x z : ℕ) : advance x z = nextAt x z := by
  rw [advance,Nat.shiftRight_one,nextAt]

theorem climb_step (x y : ℕ) (t : List ℕ) :
    climb x y t =
      let z := max (x >>> 1) (y >>> 1)
      if 0 < z then
        let r := climb (advance x z) (advance y z) (z::t)
        ⟨r.val,r.ticks+22⟩
      else ⟨t,8⟩ := by
  rw [climb]
  simp only [Nat.shiftRight_one,advance_eq]

theorem climb_range (x y : ℕ) :
    let z := max (x >>> 1) (y >>> 1)
    z ≤ max x y ∧ advance x z ≤ x ∧ advance y z ≤ y := by
  simp only [advance,Nat.shiftRight_one]
  split_ifs <;> omega

theorem grow_step {U : Type} (n : ℕ) :
    ordered (U := U) n (.inl .grow) =
      let r := climb (((n-1) <<< 1)+1) 0 []
      ⟨r.val,r.ticks+8⟩ := by
  simp only [ordered,twice]

theorem grow_range {n M : ℕ} (le : n ≤ M) :
    ((n-1) <<< 1)+1 ≤ 2*M+1 := by
  rw [twice]
  omega

end BeeKEMVariants.Dynamic.D1Wire.Codec
