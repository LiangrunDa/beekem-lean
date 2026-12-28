module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

def watch (x : User m) : Query (User m) → Option View
  | .compromise y s => if x = y then some s else none
  | _ => none

theorem watch_iff (a : Query (User m)) : watch x a = some s ↔ a = .compromise x s := by
  cases a <;> simp [watch]
  tauto

def records (qs : List (Query (User m))) (x : User m) : List View := qs.filterMap (watch x)

theorem mem_records : s ∈ records qs x ↔ Query.compromise x s ∈ qs := by
  simp [records,List.mem_filterMap,watch_iff]

theorem ordered_suffix (time : Timeline g qs) (pre rest : List (Query (User m)))
    (eq : qs = pre ++ rest) : (records rest x).Pairwise (· ⊆ ·) := by
  induction rest generalizing pre with
  | nil => exact .nil
  | cons a rest ih =>
    have prior := ih (pre ++ [a]) (by simp only [eq,List.append_assoc,List.singleton_append])
    rw [records,List.filterMap_cons]
    cases read : watch x a with
    | none => exact prior
    | some v =>
      obtain rfl := (watch_iff _).mp read
      refine List.pairwise_cons.mpr ⟨?_,prior⟩
      intro w hit
      obtain ⟨left,right,split⟩ := List.append_of_mem (mem_records.mp hit)
      have split' : qs = (pre ++ .compromise x v :: left) ++ .compromise x w :: right := by
        simp only [eq,split,List.append_assoc,List.cons_append]
      obtain ⟨_,moment⟩ := time _ _ _ _ split'
      exact moment.previous _ (by simp)

theorem records_order (time : Timeline g qs) :
    (records qs x).Pairwise (· ⊆ ·) := ordered_suffix time [] _ rfl

abbrev Chains (m r : Nat) := Fin r → User m × List View

def Spaced (r k : Nat) (qs : List (Query (User m))) : Prop :=
  ∃ z : Chains m r,
    (∀ x s, Query.compromise x s ∈ qs → ∃ l, (z l).1 = x ∧ s ∈ (z l).2) ∧
    (∀ l, (z l).2.Sublist (records qs (z l).1)) ∧
    (∀ l, (z l).2.IsChain (Gap k qs (z l).1))

theorem Spaced.enough (h : Spaced r k qs) (log : RealLog g qs) (M : Mask m q) :
    Enough r k qs M := by
  obtain ⟨z,all,sub,step⟩ := h
  let parts : Parts m r := fun l ↦ ((z l).1,(z l).2.toFinset)
  have real (l : Fin r) (v : View) (hit : v ∈ (z l).2) :
      Query.compromise (z l).1 v ∈ qs := mem_records.mp ((sub l).subset hit)
  refine ⟨parts,?_,fun l v hit ↦ real l v (List.mem_toFinset.mp hit),?_⟩
  · intro u v leak
    obtain ⟨l,eq,hit⟩ := all _ _ leak
    exact ⟨l,eq,List.mem_toFinset.mpr hit⟩
  · intro l L a ha b hb i _ lo hi up
    exact chain_interval log ((records_order log.time).sublist (sub l)) (step l) (real l)
      a ha b hb _ lo hi up

theorem Spaced.of_users (u : Finset (User m)) (bound : u.card ≤ r)
    (cover : ∀ x v, Query.compromise x v ∈ qs → x ∈ u)
    (gap : ∀ x ∈ u, (records qs x).IsChain (Gap k qs x)) : Spaced r k qs := by
  let code := u.equivFin
  let z : Chains m r := fun i ↦ if h : i.val < u.card then
      let x := (code.symm ⟨i.val,h⟩).val
      (x,records qs x)
    else (0,[])
  refine ⟨z,?_,?_,?_⟩
  · intro x v leak
    let p : u := ⟨x,cover _ _ leak⟩
    let i := code p
    let j : Fin r := ⟨i.val,i.isLt.trans_le bound⟩
    have eq : z j = (x,records qs x) := by
      have lt : j.val < u.card := i.isLt
      rw [show z j = _ from dite_eq_left lt]
      change ((code.symm (code p)).val,records qs (code.symm (code p)).val) = _
      rw [code.symm_apply_apply]
    exact ⟨j,by rw [eq],by rw [eq]; exact mem_records.mpr leak⟩
  · intro l
    unfold z
    split
    · exact .refl _
    · exact List.nil_sublist _
  · intro l
    unfold z
    split
    · rename_i lt
      exact gap _ (code.symm ⟨l.val,lt⟩).property
    · exact .nil

theorem Spaced.all (gap : ∀ x, (records qs x).IsChain (Gap k qs x)) :
    Spaced (m+1) k qs := by
  apply Spaced.of_users Finset.univ _ (fun _ _ _ ↦ Finset.mem_univ _) (fun x _ ↦ gap x)
  simp [Wide.User]

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
