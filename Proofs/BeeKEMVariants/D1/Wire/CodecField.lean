module

public import Proofs.BeeKEMVariants.D1.Wire.CodecFrame

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT

structure Field (k : Code Word) where
  put : Word → Word → Meter Word
  get : Word → Meter (Word × Word)
  write : ∀ x, k.ok x → ∀ t, (put x t).val = k.write x ++ t
  parse : ∀ x, k.ok x → ∀ t, (get (k.write x ++ t)).val = (x,t)
  output : ∀ x, k.ok x → ∀ t, (put x t).ticks ≤ 32*(k.width+1)
  input : ∀ x, k.ok x → ∀ t, (get (k.write x ++ t)).ticks ≤ 32*(k.width+1)

def fixedField (b : ℕ) : Field (fixed id b) where
  put := push
  get := pull b
  write x _ t := push_val x t
  parse x h t := by
    change x.length = b at h
    change (pull b (x ++ t)).val = _
    rw [← h,pull_val]
  output x h t := by
    change x.length = b at h
    change _ ≤ 32*(b+1)
    rw [push_cost]
    omega
  input x h t := by
    change x.length = b at h
    change (pull b (x ++ t)).ticks ≤ 32*(b+1)
    rw [← h,pull_cost]
    omega

def zeroes : ℕ → Word → Meter Word
  | 0,t => ⟨t,1⟩
  | n+1,t =>
    let a := zeroes n t
    ⟨false :: a.val,a.ticks+4⟩

theorem zeroes_spec (n : ℕ) (t : Word) :
    (zeroes n t).val = List.replicate n false ++ t ∧ (zeroes n t).ticks = 4*n+1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [zeroes,ih.1,ih.2,List.replicate_succ,List.cons_append,true_and]
    omega

def peel : Word → Meter Word
  | [] => ⟨[],1⟩
  | true::xs => ⟨xs,3⟩
  | false::xs =>
    let a := peel xs
    ⟨a.val,a.ticks+4⟩

theorem peel_spec (n : ℕ) (x : Word) :
    let v := peel (List.replicate n false ++ true :: x)
    v.val = x ∧ v.ticks = 4*n+3 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,peel,ih.1,ih.2,true_and]
    omega

def pad (cap : ℕ) (x t : Word) : Meter Word :=
  let a := size x
  let b := push x t
  let c := zeroes (cap-a.val) (true::b.val)
  ⟨c.val,a.ticks+b.ticks+c.ticks+9⟩

def unpad (cap : ℕ) (u : Word) : Meter (Word × Word) :=
  let a := pull (cap+1) u
  let b := peel a.val.1
  ⟨(b.val,a.val.2),a.ticks+b.ticks+7⟩

theorem pad_write (cap : ℕ) (x t : Word) :
    (pad cap x t).val = (padded id cap).write x ++ t := by
  simp only [pad,(zeroes_spec _ _).1,size_val,push_val,padded,id_eq,
    List.append_assoc,List.cons_append]

theorem pad_cost (cap : ℕ) (x t : Word) (le : x.length ≤ cap) :
    (pad cap x t).ticks ≤ 32*(cap+1+1) := by
  simp only [pad,(zeroes_spec _ _).2,size_val,size_cost,push_cost]
  omega

theorem unpad_spec (cap : ℕ) (x t : Word) (le : x.length ≤ cap) :
    let v := unpad cap ((padded id cap).write x ++ t)
    v.val = (x,t) ∧ v.ticks ≤ 32*(cap+1+1) := by
  let xs := (padded id cap).write x
  have len : xs.length = cap+1 := (padded id cap).size _ le
  have clean : (peel xs).val = x ∧ (peel xs).ticks = 4*(cap-x.length)+3 :=
    peel_spec (cap-x.length) x
  have out : (pull (cap+1) (xs ++ t)).val = (xs,t) := by rw [← len,pull_val]
  have cost : (pull (cap+1) (xs ++ t)).ticks = 7*(cap+1)+1 := by rw [← len,pull_cost]
  change (unpad cap (xs ++ t)).val = _ ∧ (unpad cap (xs ++ t)).ticks ≤ _
  simp only [unpad,out,cost,clean.1,clean.2,true_and]
  omega

def paddedField (cap : ℕ) : Field (padded id cap) where
  put := pad cap
  get := unpad cap
  write x _ t := pad_write cap x t
  parse x h t := (unpad_spec cap x t h).1
  output x h t := pad_cost cap x t h
  input x h t := (unpad_spec cap x t h).2

end BeeKEMVariants.Dynamic.D1Wire.Codec
