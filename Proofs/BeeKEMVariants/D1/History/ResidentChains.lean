module

public import Proofs.BeeKEMVariants.D1.History.ResidentRounds

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

theorem retained_old (stable : Resident g o) (main : Main g o) (xs : Fin w → U) (unique : Function.Injective xs)
    (fresh : ∀ j, Fresh g (xs j)) :
    ∃ h, ∃ u : Fin w ↪ ℕ, Resident h o ∧
      (∀ j ∈ h.seen, j ∈ h.inbox o ∨ j ∈ g.seen ∨ ∃ k, u k = j) ∧ Route o g h (4*w) (6*w) ∧ Main h o ∧
      Pure g (g.inbox o) h (h.inbox o) ∧ (∀ j, Old h (h.inbox o) o (xs j) (u j)) ∧
      ∀ z, z ≠ o → (∀ i, z ≠ xs i) → Still g h z := by
  induction w generalizing g with
  | zero =>
    exact ⟨g,⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩,stable,(fun _ mem ↦ .inr (.inl mem)),.nil _,main,.same (.refl _) _,
      fun i ↦ Fin.elim0 i,fun z _ _ ↦ .refl _ z⟩
  | succ w ih =>
    obtain ⟨t,i,kept,cover,one,first,ext,old,rest⟩ := former_round stable main (fresh 0)
    let ys : Fin w → U := fun j ↦ xs j.succ
    have inj : Function.Injective ys := fun _ _ eq ↦ Fin.succ_injective _ (unique eq)
    have ready (j : Fin w) : Fresh t (ys j) := by
      have ne : ys j ≠ o := fun eq ↦ (fresh j.succ).absent main.sub
        (main.inside _ (Finset.mem_singleton.mpr eq))
      have other : ys j ≠ xs 0 := fun eq ↦ Fin.succ_ne_zero j (unique eq)
      exact (rest _ ne other).fresh (fresh j.succ)
    obtain ⟨h,u,resident,coverTail,tail,last,more,others,untouched⟩ := ih kept first ys inj ready
    let ids : Fin (w+1) → ℕ := Fin.cons i u
    have seen (j : Fin (w+1)) : Old h (h.inbox o) o (xs j) (ids j) := by
      cases j using Fin.cases with
      | zero => exact old.pure more
      | succ j => exact others j
    have different : Function.Injective ids := by
      intro j k eq
      apply unique
      exact Event.update.inj ((seen j).event.symm.trans
        ((congrArg h.event eq).trans (seen k).event))
    refine ⟨h,⟨ids,different⟩,resident,?_,?_,last,ext.trans more,seen,?_⟩
    · intro j hj
      rcases coverTail j hj with done | prior | ⟨l,eq⟩
      · exact .inl done
      · rcases Finset.mem_union.mp (cover prior) with done | other
        · exact .inl (more.sub done)
        rcases Finset.mem_insert.mp other with eq | original
        · exact .inr (.inr ⟨0,eq.symm⟩)
        exact .inr (.inl original)
      exact .inr (.inr ⟨l.succ,eq⟩)
    · rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 4,Nat.add_comm _ 6]
      exact one.trans tail
    intro z zo zx
    exact (rest z zo (zx 0)).trans (untouched z zo (fun j ↦ zx j.succ))

theorem retained_pairs (stable : Resident g o) (main : Main g o) (stock : Stock g (g.inbox o) u)
    (a b : Fin r → U) (sep : Separate a b)
    (newA : ∀ i, Fresh g (a i)) (newB : ∀ i, Fresh g (b i)) :
    ∃ h, Resident h o ∧ h.seen ⊆ h.inbox o ∪ g.seen ∧ Route o g h (6*r) (12*r) ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      (∃ Ks : Fin r → View,
        (∀ i, Couple h o (a i) (b i) (Ks i) ∧ Stock h (Ks i) u ∧
          g.inbox o ⊆ Ks i ∧ Ks i ⊆ h.inbox o) ∧ Monotone Ks) ∧
      ∀ z, z ≠ o → (∀ i, z ≠ a i) → (∀ i, z ≠ b i) → Still g h z := by
  induction r generalizing g with
  | zero =>
    exact ⟨g,stable,Finset.subset_union_right,.nil _,main,.same (.refl _) _,⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun {i} ↦ Fin.elim0 i⟩,
      fun z _ _ _ ↦ .refl _ z⟩
  | succ r ih =>
    have miss {x : U} (fresh : Fresh g x) : x ≠ o :=
      fun eq ↦ fresh.absent main.sub (main.inside _ (Finset.mem_singleton.mpr eq))
    obtain ⟨t,K,kept,cover,one,first,next,freeze,sub,old,rest⟩ :=
      current_round stable main (newA 0) (newB 0) (sep.disjoint 0 0)
    have readyA (j : Fin r) : Fresh t (a j.succ) := by
      apply (rest _ (miss (newA j.succ))
        (fun eq ↦ Fin.succ_ne_zero j (sep.left eq)) (sep.disjoint _ _)).fresh
      exact newA _
    have readyB (j : Fin r) : Fresh t (b j.succ) := by
      apply (rest _ (miss (newB j.succ)) (Ne.symm (sep.disjoint _ _))
        (fun eq ↦ Fin.succ_ne_zero j (sep.right eq))).fresh
      exact newB _
    obtain ⟨h,resident,coverTail,tail,last,more,⟨Ks,others,mono⟩,untouched⟩ :=
      ih kept first (stock.pure next) _ _ sep.tail readyA readyB
    refine ⟨h,resident,tracked more.sub cover coverTail,?_,last,next.trans more,?_,?_⟩
    · rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 6,Nat.add_comm _ 12]
      exact one.trans tail
    · refine ⟨Fin.cons K Ks,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          refine ⟨old.later more.le ?_ ?_,(stock.pure freeze).later more.le,
            freeze.sub,sub.trans more.sub⟩
          · exact (untouched _ (miss (newA 0))
              (fun j eq ↦ Fin.succ_ne_zero j (sep.left eq.symm)) (fun _ ↦ sep.disjoint _ _)).box
          exact (untouched _ (miss (newB 0)) (fun _ ↦ Ne.symm (sep.disjoint _ _))
            (fun j eq ↦ Fin.succ_ne_zero j (sep.right eq.symm))).box
        | succ i =>
          obtain ⟨paired,prepared,lo,hi⟩ := others i
          exact ⟨paired,prepared,next.sub.trans lo,hi⟩
      intro i j ij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact sub.trans (others j).2.2.1
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos i) ij).elim
        | succ j => exact mono (Fin.succ_le_succ_iff.mp ij)
    intro z zo za zb
    exact (rest z zo (za 0) (zb 0)).trans
      (untouched z zo (fun j ↦ za j.succ) (fun j ↦ zb j.succ))

end BeeKEMVariants.Dynamic.D1Resident
