module

public import Proofs.BeeKEMVariants.D1.Tables.RosterDelivery

@[expose] public section

namespace BeeKEMVariants.Dynamic.CatchUp
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
    {x : Fin M} {idx : Range.Index} {is : List Nat}

def merge : List (Key M) → List (Key M) → List (Key M) × Nat
  | [], ys => (ys,1)
  | x::xs, [] => (x::xs,1)
  | x::xs, y::ys =>
    if x ≤ y then
      let out := merge xs (y::ys)
      (x::out.1,out.2+1)
    else
      let out := merge (x::xs) ys
      (y::out.1,out.2+1)
termination_by xs ys => xs.length + ys.length

theorem merge_spec (xs ys : List (Key M)) :
    (merge xs ys).1 = xs.merge ys (fun a b ↦ decide (a ≤ b)) ∧
    (merge xs ys).2 ≤ xs.length + ys.length + 1 := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [merge]
    | cons y ys jh =>
      rw [merge,List.cons_merge_cons]
      by_cases h : x ≤ y
      · simp only [h,↓reduceIte,decide_true,List.length_cons]
        obtain ⟨eq,le⟩ := ih (y::ys)
        rw [List.length_cons] at le
        exact ⟨congrArg _ eq,by omega⟩
      simp only [h,↓reduceIte,decide_false,Bool.false_eq_true,List.length_cons]
      rw [List.length_cons] at jh
      exact ⟨congrArg _ jh.1,by omega⟩

theorem merge_sorted {xs ys : List (Key M)} (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (merge xs ys).1.Pairwise (· ≤ ·) := by
  let f : Key M → Key M → Bool := fun x y ↦ decide (x ≤ y)
  have tr : ∀ i j k, f i j → f j k → f i k := by
    simp only [f,decide_eq_true_eq]
    exact fun _ _ _ ↦ le_trans
  have tot : ∀ i j, f i j || f j i := by
    simp only [f,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total
  rw [(merge_spec _ _).1]
  simpa only [f,decide_eq_true_eq] using
    (List.pairwise_merge (le := f) tr tot xs ys
      (by simpa only [f,decide_eq_true_eq] using hx)
      (by simpa only [f,decide_eq_true_eq] using hy))

theorem merge_perm (xs ys : List (Key M)) :
    (merge xs ys).1.Perm (xs ++ ys) := by
  rw [(merge_spec _ _).1]
  exact List.merge_perm_append _

structure Halves (M : Nat) where
  left : List (Key M)
  right : List (Key M)
  frames : Nat

def halve : List (Key M) → Halves M
  | [] => ⟨[],[],1⟩
  | x::xs =>
    let out := halve xs
    ⟨x::out.right,out.left,out.frames+1⟩

theorem halve_spec (xs : List (Key M)) :
    let h := halve xs
    (h.left ++ h.right).Perm xs ∧ h.right.length ≤ h.left.length ∧
      h.left.length ≤ h.right.length + 1 ∧ h.frames = xs.length + 1 := by
  induction xs with
  | nil => simp [halve]
  | cons x xs ih =>
    obtain ⟨perm,le,lt,eq⟩ := ih
    simp only [halve,List.length_cons,List.cons_append]
    exact ⟨List.Perm.cons _ (List.perm_append_comm.trans perm),lt,
      Nat.succ_le_succ le,congrArg Nat.succ eq⟩

def order : Nat → List (Key M) → List (Key M) × Nat
  | 0, xs => (xs,1)
  | _+1, [] => ([],1)
  | _+1, [k] => ([k],1)
  | d+1, x::y::xs =>
    let h := halve (x::y::xs)
    let l := order d h.left
    let r := order d h.right
    let o := merge l.1 r.1
    (o.1,1+h.frames+l.2+r.2+o.2)

theorem order_spec (f d : Nat) (xs : List (Key M)) (enough : xs.length ≤ f)
    (height : xs.length ≤ 2^d) :
    let out := order f xs
    out.1.Perm xs ∧ out.1.Pairwise (· ≤ ·) ∧ out.2 ≤ xs.length * d * 6 + 1 := by
  induction f generalizing d xs with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    simp [nil,order]
  | succ f ih =>
    match xs with
    | [] => simp [order]
    | [x] => simp [order]
    | x::y::tail =>
      cases d with
      | zero => simp at height
      | succ d =>
        let xs := x :: y :: tail
        let h := halve xs
        have spec := halve_spec xs
        have perm : (h.left ++ h.right).Perm xs := spec.1
        have le : h.right.length ≤ h.left.length := spec.2.1
        have lt : h.left.length ≤ h.right.length + 1 := spec.2.2.1
        have cost : h.frames = xs.length + 1 := spec.2.2.2
        have sum : h.left.length + h.right.length = xs.length := by
          rw [← List.length_append,perm.length_eq]
        have large : 2 ≤ xs.length := by simp [xs]
        change xs.length ≤ f+1 at enough
        change xs.length ≤ 2^(d+1) at height
        rw [Nat.pow_succ] at height
        obtain ⟨pl,sl,cl⟩ := ih d h.left (by omega) (by omega)
        obtain ⟨pr,sr,cr⟩ := ih d h.right (by omega) (by omega)
        have c := (merge_spec (order f h.left).1 (order f h.right).1).2
        rw [pl.length_eq,pr.length_eq,sum] at c
        rw [order]
        refine ⟨(merge_perm _ _).trans ((pl.append pr).trans perm),merge_sorted sl sr,?_⟩
        change 1+h.frames+(order f h.left).2+(order f h.right).2+
            (merge (order f h.left).1 (order f h.right).1).2 ≤ xs.length * (d+1) * 6 + 1
        have bounds := Nat.add_le_add cl cr
        rw [Nat.mul_add,Nat.mul_one]
        have both : h.left.length*d + h.right.length*d = xs.length*d := by
          rw [← Nat.add_mul,sum]
        omega

def count : List (Key M) → Nat × Nat
  | [] => (0,1)
  | _::xs =>
    let q := count xs
    (q.1+1,q.2+1)

theorem count_spec (xs : List (Key M)) : count xs = (xs.length,xs.length+1) := by
  induction xs <;> simp_all [count]

def sort (xs : List (Key M)) : List (Key M) × Nat :=
  let q := count xs
  let v := order q.1 xs
  (v.1,q.2+v.2)

def sorting (h : Nat) := h * (h.log2 + 1) * 6 + h + 2

theorem sort_spec (xs : List (Key M)) {n : Nat} (bound : xs.length ≤ n) :
    (sort xs).1.Perm xs ∧ (sort xs).1.Pairwise (· ≤ ·) ∧ (sort xs).2 ≤ sorting n := by
  have small : xs.length ≤ 2^(n.log2+1) := bound.trans (Nat.lt_log2_self).le
  obtain ⟨p,s,c⟩ := order_spec xs.length (n.log2+1) xs le_rfl small
  rw [sort,count_spec]
  refine ⟨p,s,?_⟩
  change xs.length+1 + (order xs.length xs).2 ≤ sorting n
  have mul := Nat.mul_le_mul_right (n.log2+1) bound
  unfold sorting
  omega

end BeeKEMVariants.Dynamic.CatchUp
