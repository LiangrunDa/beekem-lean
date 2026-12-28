module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRotateValue

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

namespace Rotation

variable {r t : Nat}

def weight (r t j i : Nat) : ℤ :=
  if j < r ∨ (j = r ∧ i < t) then -1 else 1

theorem single (r t j i : Nat) :
    weight r (t+1) j i = if j = r ∧ i = t then -weight r t j i else weight r t j i := by
  unfold weight
  split_ifs <;> omega

theorem next (r n j : Nat) (i : Fin n) : weight r n j i.val = weight (r+1) 0 j i.val := by
  unfold weight
  split_ifs <;> omega

def signed (n r t j : Nat) (p : Bool → Fin (n+n) → Bool) :=
  (∑ i : Fin n, sign p (Fin.castAdd n i)) +
    ∑ i : Fin n, weight r t j i.val * sign p (Fin.natAdd n i)

def test (a n r t : Nat) (f : Fin s → Bool → Fin (n+n) → Bool) :=
  s ≤ 2*(univ.filter fun j ↦ (a : ℤ)*|signed n r t j.val (f j)| ≤ 4*n).card

def Stable (s n : Nat) (T : Nat → Nat → Prop) :=
  ∀ j : Fin s, ∀ i : Fin n, T j.val i.val ↔ T j.val (i.val+1)

theorem test_next {f : Fin s → Bool → Fin (n+n) → Bool} :
    test a n r n f ↔ test a n (r+1) 0 f := by
  simp only [test,signed,next]
  rfl

theorem Stable.ends {T : Nat → Nat → Prop} (h : Stable s n T)
    (connect : ∀ j, T j n ↔ T (j+1) 0) : T 0 0 ↔ T s 0 := by
  have row (j : Fin s) (t : Nat) (le : t ≤ n) : T j.val 0 ↔ T j.val t := by
    induction t with
    | zero => rfl
    | succ t ih => exact (ih (by omega)).trans (h j ⟨t,le⟩)
  suffices ∀ j ≤ s, T 0 0 ↔ T j 0 from this s le_rfl
  intro j le
  induction j with
  | zero => rfl
  | succ j ih =>
    exact ((ih (by omega)).trans (row ⟨j,le⟩ n le_rfl)).trans (connect j)

def matrix (p : Bool → I → Bool) (y : Fin s → Row I n)
    (j : Fin s) : Bool → Fin (n+n) → Bool :=
  sample p (Fin.append (y j).1 (y j).2)

omit [Fintype I] in
theorem initial (p : Bool → I → Bool) (y : Fin s → Row I n)
    (j : Fin s) (no : ∀ i : Fin n, weight r t j.val i.val = 1) :
    signed n r t j.val (matrix p y j) = value p (y j).1 + value p (y j).2 := by
  simp only [signed,no,one_mul,matrix,value,sign,sample,Fin.append_left,Fin.append_right]

omit [Fintype I] in
theorem final_row (p : Bool → I → Bool) (y : Fin s → Row I n)
    (j : Fin s) (done : j.val < r) :
    signed n r t j.val (matrix p y j) = value p (y j).1 - value p (y j).2 := by
  have eq (i : Fin n) : weight r t j.val i.val = -1 :=
    ite_eq_left (Or.inl done)
  simp only [signed,eq,neg_one_mul,sum_neg_distrib,matrix,value,sign,sample,
    Fin.append_left,Fin.append_right,sub_eq_add_neg]

end Rotation

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
