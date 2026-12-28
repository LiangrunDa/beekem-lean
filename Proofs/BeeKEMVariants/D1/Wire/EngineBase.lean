module

public import Proofs.BeeKEMVariants.D1.Wire.Codec
public import Proofs.BeeKEMVariants.D1.Machine.TapeVerified

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

variable {α : Type} {b n : ℕ}

structure Run (α : Type) where
  val : α
  cost : Counts
  ticks : ℕ

def Run.work (v : Run α) : Work α := ⟨v.val,v.cost⟩

structure Output where
  patch : Patch Word Word
  own : Option (Word × Word)
  word : Option Word

def raw (v : Entropy.Result b) : Output := ⟨v.patch,v.own,v.word.map List.ofFn⟩

theorem raw_inj : Function.Injective (raw (b := b)) := by
  rintro ⟨p,x,y⟩ ⟨p',x',y'⟩ h
  obtain ⟨rfl,rfl,e⟩ := Output.mk.inj h
  have eq : y = y' := Option.map_injective List.ofFn_injective e
  rw [eq]

def restore (b : ℕ) (v : Output) : Entropy.Result b :=
  ⟨v.patch,v.own,v.word.map fun w ↦ fun i ↦ (w[i.val]?).getD false⟩

theorem restore_raw (v : Entropy.Result b) : restore b (raw v) = v := by
  rcases v with ⟨p,x,_|y⟩
  · rfl
  simp only [restore,raw,Option.map_some,Entropy.Result.mk.injEq,true_and,Option.some.injEq]
  funext i
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

def asWork (b : ℕ) (r : Run Output) : Work (Entropy.Result b) := ⟨restore b r.val,r.cost⟩

def mix : Word → Word → Codec.Meter Word
  | x::xs,y::ys =>
    let r := mix xs ys
    ⟨Bool.xor x y :: r.val,r.ticks+9⟩
  | _,_ => ⟨[],2⟩

theorem mix_spec (m pad : Word) :
    (mix m pad).val = m.zipWith Bool.xor pad ∧
    (mix m pad).ticks = 9*(mix m pad).val.length+2 := by
  induction m generalizing pad with
  | nil => cases pad <;> exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases pad with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys =>
      obtain ⟨h,c⟩ := ih ys
      rw [mix,List.zipWith_cons_cons]
      simp only [h,List.length_cons,true_and]
      rw [h] at c
      omega

variable (C : Local) (z : ℕ)

def makeCipher (seed pk m : Word) : Run Open.Box :=
  let temp := C.pair (z,seed)
  let pad := C.share (z,pk,temp.2)
  let cipher := mix m pad
  ⟨(temp.1,cipher.val),⟨1,1,1,0⟩,cipher.ticks+14⟩

theorem seal_eq (s : Bits n) (pk m : Word) :
    (makeCipher C z (List.ofFn s) pk m).work = boxOf C z s pk m := by
  simp only [makeCipher,Run.work,(mix_spec ..).1]
  rfl

theorem seal_cost (seed pk m : Word) :
    (makeCipher C z seed pk m).ticks = 9*(makeCipher C z seed pk m).val.2.length + 16 := by
  simp only [makeCipher,(mix_spec ..).2,Nat.add_assoc]

structure Keyed where
  id : ℕ
  pair : Word × Word
  left : Word
  right : Word

def allocate : List D1Tape.Row → Run (List Keyed)
  | [] => ⟨[],⟨0,0,0,0⟩,1⟩
  | r::rs =>
    let key := C.pair (z,r.key)
    let tail := allocate rs
    ⟨⟨r.id,key,r.left,r.right⟩::tail.val,Counts.plus ⟨1,0,0,0⟩ tail.cost,tail.ticks+14⟩

theorem allocate_cost (rs : List D1Tape.Row) :
    (allocate C z rs).cost = ⟨rs.length,0,0,0⟩ ∧
    (allocate C z rs).ticks = 14*rs.length+1 ∧ (allocate C z rs).val.length = rs.length := by
  induction rs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    simp only [allocate,ih.1,ih.2.1,ih.2.2,List.length_cons,Counts.plus,Counts.mk.injEq]
    simp only [Nat.add_comm 1 rs.length, true_and, and_true]
    omega

def keyed (t : Coins n b) (i : ℕ) : Keyed :=
  ⟨i,Open.pair C z (t.key i),List.ofFn (t.temp i false),List.ofFn (t.temp i true)⟩

theorem allocate_map (t : Coins n b) (is : List ℕ) :
    (allocate C z (is.map (D1Tape.rowOf t))).val = is.map (keyed C z t) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,allocate,ih]
    rfl

end BeeKEMVariants.Dynamic.D1Wire.Engine
