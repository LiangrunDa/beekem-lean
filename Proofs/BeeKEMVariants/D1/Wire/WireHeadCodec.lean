module

public import Proofs.BeeKEMVariants.D1.Wire.Wire
public import Mathlib.Data.Nat.Size

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM.Security.PPT

variable {α β γ δ : Type}

structure Format (α β : Type) where
  put : α → List β
  get : List β → α × List β
  undo : ∀ x tail, get (put x ++ tail) = (x,tail)

namespace Format

def atom (d : α) : Format α α where
  put x := [x]
  get xs := (xs.headD d,xs.tail)
  undo _ _ := rfl

def pair (a : Format α γ) (b : Format β γ) : Format (α × β) γ where
  put x := a.put x.1 ++ b.put x.2
  get u :=
    let s := a.get u
    let t := b.get s.2
    ((s.1,t.1),t.2)
  undo x tail := by simp only [List.append_assoc,a.undo,b.undo]

def map (a : Format α γ) (up : β → α) (down : α → β) (left : Function.LeftInverse down up) :
    Format β γ where
  put x := a.put (up x)
  get u := ((down (a.get u).1),(a.get u).2)
  undo x tail := by simp only [a.undo,left x]

def through (a : Format α γ) (b : Format (List γ) δ) : Format α δ where
  put x := b.put (a.put x)
  get u :=
    let v := b.get u
    ((a.get v.1).1,v.2)
  undo x tail := by
    have eq : a.get (a.put x) = (x,[]) := by simpa using a.undo x []
    simp only [b.undo,eq]

def copies (a : Format α γ) : ℕ → List γ → List α × List γ
  | 0,u => ([],u)
  | n+1,u =>
    let x := a.get u
    let y := copies a n x.2
    (x.1 :: y.1,y.2)

theorem copies_eq (a : Format α γ) (xs : List α) (tail : List γ) :
    copies a xs.length (xs.flatMap a.put ++ tail) = (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,copies,a.undo,ih]

def many (a : Format α γ) (len : Format ℕ γ) (pos : ∀ x, 0 < (a.put x).length) :
    Format (List α) γ where
  put xs := len.put xs.length ++ xs.flatMap a.put
  get u :=
    let size := len.get u
    if size.1 ≤ size.2.length then copies a size.1 size.2 else ([],[])
  undo xs tail := by
    have bound : xs.length ≤ (xs.flatMap a.put ++ tail).length := by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons x xs ih =>
        rw [List.flatMap_cons,List.append_assoc,List.length_append,List.length_cons]
        have := pos x
        omega
    simp only [List.append_assoc,len.undo,ite_eq_left bound,copies_eq]

def alt (a : Format α ℕ) (b : Format β ℕ) : Format (α ⊕ β) ℕ where
  put x := match x with
    | .inl u => 0 :: a.put u
    | .inr v => 1 :: b.put v
  get u :=
    if u.headD 0 = 0 then (.inl (a.get u.tail).1,(a.get u.tail).2)
    else (.inr (b.get u.tail).1,(b.get u.tail).2)
  undo x tail := by cases x <;> simp [a.undo,b.undo]

def checked [DecidableEq γ] (a : Format α γ) (u : List γ) : Option α :=
  let x := (a.get u).1
  if a.put x = u then some x else none

theorem checked_iff [DecidableEq γ] (a : Format α γ) (u : List γ) (x : α) :
    a.checked u = some x ↔ a.put x = u := by
  constructor
  · dsimp only [checked]
    split
    · intro h
      rwa [← Option.some.inj h]
    intro h
    contradiction
  rintro rfl
  have eq : a.get (a.put x) = (x,[]) := by simpa using a.undo x []
  simp [checked,eq]

end Format

def putDigits : Word → Word
  | [] => [false]
  | b :: bs => true :: b :: putDigits bs

def getNat : Word → ℕ × Word
  | [] => (0,[])
  | false::xs => (0,xs)
  | [true] => (0,[])
  | true::b::xs =>
    let v := getNat xs
    (Nat.bit b v.1,v.2)

def binary : Format ℕ Bool where
  put x := putDigits x.bits
  get := getNat
  undo x tail := by
    induction x using Nat.binaryRec' with
    | zero => rfl
    | bit b n h ih =>
      simp only [Nat.bits_append_bit n b h,putDigits,List.cons_append,getNat,ih]

def width (n : ℕ) := 2*n.size + 1

theorem width_mono {i j : ℕ} (le : i ≤ j) : width i ≤ width j :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le_size le)) _

@[simp] theorem binary_length (x : ℕ) : (binary.put x).length = width x := by
  have go (bs : Word) : (putDigits bs).length = 2*bs.length + 1 := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [putDigits,List.length_cons,List.length_cons,ih,List.length_cons]
      omega
  simp only [binary,go,Nat.size_eq_bits_len,width]

abbrev uint := Format.atom (0 : ℕ)
abbrev blob := (Format.atom false).many binary (fun _ ↦ by exact Nat.zero_lt_one)
abbrev numbers := binary.many binary (by intro x; rw [binary_length]; exact Nat.zero_lt_succ _)

@[simp] theorem blob_length (u : Word) : (blob.put u).length = width u.length + u.length := by
  change (binary.put u.length ++ u.flatMap (fun b ↦ [b])).length = _
  simp

theorem numbers_length (xs : List ℕ) :
    (numbers.put xs).length = ((xs.length :: xs).map width).sum := by
  have more (ys : List ℕ) : (ys.flatMap binary.put).length = (ys.map width).sum := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.flatMap_cons,List.length_append,binary_length,ih,
        List.map_cons,List.sum_cons]
  change (binary.put xs.length ++ xs.flatMap binary.put).length = _
  rw [List.length_append,binary_length,more,List.map_cons,List.sum_cons]

def widest (xs : List ℕ) := width (xs.foldr max 0)

theorem width_le {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : width x ≤ widest xs := by
  apply width_mono
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | mem
    · exact le_max_left ..
    exact (ih mem).trans (le_max_right ..)

theorem numbers_bound (xs : List ℕ) :
    (numbers.put xs).length ≤ (xs.length+1) * widest (xs.length :: xs) := by
  rw [numbers_length]
  have h := List.sum_le_length_nsmul ((xs.length :: xs).map width) (widest (xs.length :: xs))
    (by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      exact width_le hx)
  simpa using h

end BeeKEMVariants.Dynamic.D1Wire.Meta
