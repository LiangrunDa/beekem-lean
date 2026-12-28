module

public import Proofs.BeeKEMVariants.D1.Wire.CodecList

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT

def sendNumber (x : ℕ) (t : Word) : Meter Word :=
  if _ : x = 0 then ⟨false::t,3⟩ else
    let a := sendNumber (x/2) t
    ⟨true :: x.bodd :: a.val,a.ticks+10⟩
termination_by x
decreasing_by omega

def readNumber : Word → Meter (ℕ × Word)
  | [] => ⟨(0,[]),1⟩
  | false::t => ⟨(0,t),3⟩
  | [true] => ⟨(0,[]),4⟩
  | true::b::t =>
    let a := readNumber t
    ⟨(Nat.bit b a.val.1,a.val.2),a.ticks+10⟩

theorem numbers_spec (x : ℕ) (t : Word) :
    (sendNumber x t).val = Meta.binary.put x ++ t ∧
    (sendNumber x t).ticks = 10*x.size+3 ∧
    (readNumber (Meta.binary.put x ++ t)).val = (x,t) ∧
    (readNumber (Meta.binary.put x ++ t)).ticks = 10*x.size+3 := by
  dsimp only [Meta.binary]
  induction x using Nat.binaryRec' with
  | zero => rw [sendNumber]; exact ⟨rfl,rfl,rfl,rfl⟩
  | bit b n h ih =>
    have nz := Nat.bit_ne_zero_iff.mpr h
    rw [sendNumber,dite_eq_right nz,Nat.bit_div_two,Nat.bodd_bit,Nat.bits_append_bit n b h,
      Meta.putDigits,Nat.size_bit nz]
    simp only [List.cons_append,readNumber,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    exact ⟨trivial,by omega,trivial,by omega⟩

def binary : Engine ℕ Bool where
  code := Meta.binary.put
  put := sendNumber
  get := readNumber
  rate := 5
  out x t := (numbers_spec x t).1
  back x t := (numbers_spec x t).2.2.1
  writeCost x t := by
    rw [(numbers_spec x t).2.1,Meta.binary_length,Meta.width]
    omega
  readCost x t := by
    rw [(numbers_spec x t).2.2.2,Meta.binary_length,Meta.width]
    omega

def numbers := binary.many (by
  intro x
  change 0 < (Meta.binary.put x).length
  rw [Meta.binary_length]
  exact Nat.zero_lt_succ _) binary

def group := (Engine.atom false).many (fun _ ↦ Nat.zero_lt_one) binary

theorem numbers_code (xs : List ℕ) : numbers.code xs = Meta.numbers.put xs := rfl

theorem group_code (xs : Word) : group.code xs = Meta.blob.put xs := rfl

theorem token_bound (xs : List ℕ) : xs.length ≤ (numbers.code xs).length := by
  have pos (x : ℕ) : 0 < (binary.code x).length := by
    change 0 < (Meta.binary.put x).length
    rw [Meta.binary_length]
    exact Nat.zero_lt_succ _
  have h := Engine.many_length binary pos xs
  change xs.length ≤ (binary.code xs.length ++ xs.flatMap binary.code).length
  rw [List.length_append]
  omega

end BeeKEMVariants.Dynamic.D1Wire.Codec
