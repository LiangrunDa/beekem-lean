module

public import Proofs.BeeKEMVariants.D1.Wire.CodecBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec.Engine

variable {α β : Type} (e : Engine α β)

def putEach : List α → List β → Meter (List β)
  | [],t => ⟨t,1⟩
  | x::xs,t =>
    let a := putEach xs t
    let b := e.put x a.val
    ⟨b.val,b.ticks+a.ticks+6⟩

def getEach : ℕ → List β → Meter (List α × List β)
  | 0,t => ⟨([],t),1⟩
  | n+1,t =>
    if t.isEmpty then ⟨([],[]),3⟩ else
      let a := e.get t
      let b := getEach n a.val.2
      ⟨(a.val.1 :: b.val.1,b.val.2),a.ticks+b.ticks+10⟩

theorem putEach_val (xs : List α) (t : List β) :
    (putEach e xs t).val = xs.flatMap e.code ++ t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [putEach,e.out,ih,List.flatMap_cons,List.append_assoc]

variable (pos : ∀ x, 0 < (e.code x).length)

private theorem each_bound {p q r x y : ℕ} (head : p ≤ r*(x+1))
    (tail : q ≤ (2*r+10)*y+1) (h : 0 < x) :
    p+q+10 ≤ (2*r+10)*(x+y)+1 := by
  have le := head.trans (Nat.mul_le_mul_left r (show x+1 ≤ 2*x by omega))
  rw [← Nat.mul_assoc,Nat.mul_comm r 2] at le
  rw [Nat.mul_add,Nat.add_mul _ _ x]
  omega

include pos

theorem many_length (xs : List α) : xs.length ≤ (xs.flatMap e.code).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have := pos x
    omega

theorem putEach_cost (xs : List α) (t : List β) :
    (putEach e xs t).ticks ≤ (2*e.rate+10)*(xs.flatMap e.code).length+1 := by
  induction xs with
  | nil => simp [putEach]
  | cons x xs ih =>
    simp only [putEach,List.flatMap_cons,List.length_append]
    exact (Nat.add_le_add_left (show 6 ≤ 10 by decide) _).trans
      (each_bound (e.writeCost _ _) ih (pos x))

theorem getEach_spec (xs : List α) (t : List β) :
    let a := getEach e xs.length (xs.flatMap e.code ++ t)
    a.val = (xs,t) ∧ a.ticks ≤ (2*e.rate+10)*(xs.flatMap e.code).length+1 := by
  induction xs with
  | nil => simp [getEach]
  | cons x xs ih =>
    have head : (e.code x ++ (xs.flatMap e.code ++ t)).isEmpty = false := by
      have len := pos x
      cases h : e.code x with
      | nil => simp [h] at len
      | cons => rfl
    dsimp only at ih ⊢
    simp only [List.length_cons,List.flatMap_cons,List.length_append,List.append_assoc,
      getEach,head,Bool.false_eq_true,ite_false,e.back,ih.1,true_and]
    exact each_bound (e.readCost _ _) ih.2 (pos x)

omit pos in
private theorem items {p r n u m : ℕ} (cost : p ≤ (2*r+10)*n+1)
    (le : u ≤ n) (offset : m ≤ 4*u+8) : p+m ≤ (2*r+19)*(n+1) := by
  rw [Nat.mul_succ,Nat.add_mul]
  rw [Nat.add_mul] at cost
  omega

def many (length : Engine ℕ β) : Engine (List α) β where
  code xs := length.code xs.length ++ xs.flatMap e.code
  put xs t :=
    let count := size xs
    let body := putEach e xs t
    let header := length.put count.val body.val
    ⟨header.val,header.ticks+(body.ticks+(count.ticks+7))+5⟩
  get t :=
    let count := length.get t
    let body := getEach e count.val.1 count.val.2
    ⟨body.val,count.ticks+(body.ticks+6)+5⟩
  rate := length.rate + (2*e.rate+19) + 5
  out xs t := by simp only [size_val,length.out,putEach_val,List.append_assoc]
  back xs t := by
    simp only [List.append_assoc,length.back]
    exact (getEach_spec e pos xs t).1
  writeCost xs t := by
    simp only [List.length_append,size_val,size_cost]
    exact pair_rate (length.writeCost _ _)
      (items (putEach_cost e pos xs t) (many_length e pos xs) (show 4*xs.length+1+7 ≤ 4*xs.length+8 by omega))
  readCost xs t := by
    simp only [List.length_append,List.append_assoc,length.back]
    exact pair_rate (length.readCost _ _)
      (items (getEach_spec e pos xs t).2 (many_length e pos xs) (by omega))

end BeeKEMVariants.Dynamic.D1Wire.Codec.Engine
