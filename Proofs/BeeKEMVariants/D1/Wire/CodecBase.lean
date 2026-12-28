module

public import Proofs.BeeKEMVariants.D1.Wire.WireHead

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT

variable {α β γ : Type}

structure Meter (α : Type) where
  val : α
  ticks : ℕ

def size : List α → Meter ℕ
  | [] => ⟨0,1⟩
  | _ :: xs =>
    let t := size xs
    ⟨t.val+1,t.ticks+4⟩

@[simp] theorem size_val (xs : List α) : (size xs).val = xs.length := by
  induction xs <;> simp_all only [size,List.length_nil,List.length_cons]

@[simp] theorem size_cost (xs : List α) : (size xs).ticks = 4*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [size,List.length_cons]; dsimp only; omega

def push : List α → List α → Meter (List α)
  | [],t => ⟨t,1⟩
  | x::xs,t =>
    let a := push xs t
    ⟨x::a.val,a.ticks+5⟩

@[simp] theorem push_val (xs t : List α) : (push xs t).val = xs ++ t := by
  induction xs <;> simp_all only [push,List.nil_append,List.cons_append]

@[simp] theorem push_cost (xs t : List α) : (push xs t).ticks = 5*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [push,List.length_cons]; dsimp only; omega

def pull : ℕ → List α → Meter (List α × List α)
  | 0,t => ⟨([],t),1⟩
  | _+1,[] => ⟨([],[]),2⟩
  | n+1,x::xs =>
    let r := pull n xs
    ⟨(x::r.val.1,r.val.2),r.ticks+7⟩

@[simp] theorem pull_val (xs t : List α) :
    (pull xs.length (xs ++ t)).val = (xs,t) := by
  induction xs <;> simp_all only [pull,List.length_nil,List.length_cons,List.nil_append,List.cons_append]

@[simp] theorem pull_cost (xs t : List α) :
    (pull xs.length (xs ++ t)).ticks = 7*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.cons_append,pull]
    dsimp only
    omega

structure Engine (α β : Type) where
  code : α → List β
  put : α → List β → Meter (List β)
  get : List β → Meter (α × List β)
  rate : ℕ
  out : ∀ x t, (put x t).val = code x ++ t
  back : ∀ x t, (get (code x ++ t)).val = (x,t)
  writeCost : ∀ x t, (put x t).ticks ≤ rate*((code x).length+1)
  readCost : ∀ x t, (get (code x ++ t)).ticks ≤ rate*((code x).length+1)

namespace Engine

def atom (d : α) : Engine α α where
  code x := [x]
  put x t := ⟨x::t,2⟩
  get t := match t with
    | [] => ⟨(d,[]),2⟩
    | x::xs => ⟨(x,xs),3⟩
  rate := 2
  out _ _ := rfl
  back _ _ := rfl
  writeCost _ _ := by change 2 ≤ 4; decide
  readCost _ _ := by change 3 ≤ 4; decide

def empty : Engine Unit ℕ where
  code _ := []
  put _ t := ⟨t,1⟩
  get t := ⟨((),t),1⟩
  rate := 1
  out _ _ := rfl
  back _ _ := rfl
  writeCost _ _ := Nat.le_refl 1
  readCost _ _ := Nat.le_refl 1

theorem pair_rate {x y r s p q c : ℕ}
    (l : p ≤ r*(x+1)) (h : q ≤ s*(y+1)) :
    p+q+c ≤ (r+s+c)*(x+y+1) := by
  have l' := l.trans (Nat.mul_le_mul_left r (show x+1 ≤ x+y+1 by omega))
  have h' := h.trans (Nat.mul_le_mul_left s (show y+1 ≤ x+y+1 by omega))
  have c' : c ≤ c*(x+y+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Nat.add_mul,Nat.add_mul]
  omega

def pair (a : Engine α γ) (b : Engine β γ) : Engine (α × β) γ where
  code x := a.code x.1 ++ b.code x.2
  put x t :=
    let v := b.put x.2 t
    let w := a.put x.1 v.val
    ⟨w.val,w.ticks+v.ticks+6⟩
  get t :=
    let v := a.get t
    let w := b.get v.val.2
    ⟨((v.val.1,w.val.1),w.val.2),v.ticks+w.ticks+6⟩
  rate := a.rate+b.rate+6
  out x t := by simp only [a.out,b.out,List.append_assoc]
  back x t := by simp only [List.append_assoc,a.back,b.back]
  writeCost x t := by
    rw [List.length_append]
    exact pair_rate (a.writeCost _ _) (b.writeCost _ _)
  readCost x t := by
    simp only [List.length_append,List.append_assoc,a.back]
    exact pair_rate (a.readCost _ _) (b.readCost _ _)

def convert (a : Engine α γ) (up : β → α) (down : α → β)
    (left : Function.LeftInverse down up) : Engine β γ where
  code x := a.code (up x)
  put x t :=
    let v := a.put (up x) t
    ⟨v.val,v.ticks+24⟩
  get t :=
    let v := a.get t
    ⟨(down v.val.1,v.val.2),v.ticks+24⟩
  rate := a.rate+24
  out x t := a.out _ _
  back x t := by simp only [a.back,left x]
  writeCost x t := by
    have h := a.writeCost (up x) t
    rw [Nat.add_mul]
    dsimp only
    omega
  readCost x t := by
    have h := a.readCost (up x) t
    rw [Nat.add_mul]
    dsimp only
    omega

def alt (a : Engine α ℕ) (b : Engine β ℕ) : Engine (α ⊕ β) ℕ where
  code
    | .inl x => 0 :: a.code x
    | .inr y => 1 :: b.code y
  put x t := match x with
    | .inl z => let r := a.put z t; ⟨0::r.val,r.ticks+6⟩
    | .inr z => let r := b.put z t; ⟨1::r.val,r.ticks+6⟩
  get t :=
    if t.headD 0 = 0 then
      let r := a.get t.tail
      ⟨(.inl r.val.1,r.val.2),r.ticks+8⟩
    else
      let r := b.get t.tail
      ⟨(.inr r.val.1,r.val.2),r.ticks+8⟩
  rate := a.rate + b.rate + 8
  out x t := by cases x <;> simp only [a.out,b.out,List.cons_append]
  back x t := by cases x <;> simp [a.back,b.back]
  writeCost x t := by
    cases x with
    | inl z =>
      simpa only [List.length_cons,Nat.add_zero] using
        (show (a.put z t).ticks+6 ≤ (a.rate+b.rate+8)*((a.code z).length+1+1) from by
          rw [Nat.add_mul,Nat.add_mul]; have := a.writeCost z t; rw [Nat.mul_succ a.rate]; omega)
    | inr z =>
      change (b.put z t).ticks+6 ≤ _*((1 :: b.code z).length+1)
      rw [List.length_cons,Nat.add_mul,Nat.add_mul,Nat.mul_succ b.rate]
      have := b.writeCost z t
      omega
  readCost x t := by
    cases x with
    | inl z =>
      simp only [List.cons_append,List.headD_cons,ite_true,List.tail_cons,List.length_cons]
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ a.rate]
      have := a.readCost z t
      omega
    | inr z =>
      simp only [List.cons_append,List.headD_cons,one_ne_zero,ite_false,List.tail_cons,List.length_cons]
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ b.rate]
      have := b.readCost z t
      omega

end Engine
end BeeKEMVariants.Dynamic.D1Wire.Codec
