module

public import Proofs.BeeKEMVariants.D1.Index.ReadySchedulePast

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

omit [DecidableEq U] in
theorem couples_cons (o : U) (a b : Fin (r+1) → U) (c : ℕ) :
    couples o a b c = partners o (a 0) (b 0) c ++
      couples o (fun i : Fin r ↦ a i.succ) (fun i ↦ b i.succ) (c+3) := by
  rw [couples,List.finRange_succ,List.flatMap_cons,List.flatMap_map,couples]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,Fin.val_succ,Nat.mul_succ]
  congr 2
  funext i
  rw [show c + (3*i.val+3) = c+3+3*i.val by omega]

theorem ordered_couples (main : Main g o) (stock : Stock g (g.inbox o) u)
    (a b : Fin r → U) (sep : Separate a b)
    (newA : ∀ i, Fresh g (a i)) (newB : ∀ i, Fresh g (b i)) :
    ∃ h, Steps o g h (6*r) (couples o a b (g.count o o)) ∧
      (∀ i, h.count o (a i) = 2) ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      (∃ Ks : Fin r → View,
        (∀ i, Couple h o (a i) (b i) (Ks i) ∧ Stock h (Ks i) u ∧
          g.inbox o ⊆ Ks i ∧ Ks i ⊆ h.inbox o) ∧ Monotone Ks) ∧
      ∀ z, z ≠ o → (∀ i, z ≠ a i) → (∀ i, z ≠ b i) → Still g h z := by
  induction r generalizing g with
  | zero =>
    exact ⟨g,.nil _,fun i ↦ Fin.elim0 i,main,.same (.refl _) _,⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun {i} ↦ Fin.elim0 i⟩,
      fun z _ _ _ ↦ .refl _ z⟩
  | succ r ih =>
    have miss {x : U} (fresh : Fresh g x) : x ≠ o :=
      fun eq ↦ fresh.absent main.sub (main.inside _ (Finset.mem_singleton.mpr eq))
    obtain ⟨t,K,one,inc,second,first,next,freeze,sub,old,rest⟩ :=
      new_round main (newA 0) (newB 0) (sep.disjoint 0 0)
    have readyA (j : Fin r) : Fresh t (a j.succ) := by
      apply (rest _ (miss (newA j.succ))
        (fun eq ↦ Fin.succ_ne_zero j (sep.left eq)) (sep.disjoint _ _)).fresh
      exact newA _
    have readyB (j : Fin r) : Fresh t (b j.succ) := by
      apply (rest _ (miss (newB j.succ)) (Ne.symm (sep.disjoint _ _))
        (fun eq ↦ Fin.succ_ne_zero j (sep.right eq))).fresh
      exact newB _
    obtain ⟨h,tail,counts,last,more,⟨Ks,others,mono⟩,untouched⟩ :=
      ih first (stock.pure next) _ _ sep.tail readyA readyB
    refine ⟨h,?_,?_,last,next.trans more,?_,?_⟩
    · rw [Nat.mul_succ,Nat.add_comm _ 6,couples_cons,← inc]
      exact one.trans tail
    · intro j
      cases j using Fin.cases with
      | zero =>
        have keep := untouched _ (miss (newA 0))
          (fun j eq ↦ Fin.succ_ne_zero j (sep.left eq.symm)) (fun _ ↦ sep.disjoint _ _)
        rw [same_count more.le keep.box,second]
      | succ j => exact counts j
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

end BeeKEMVariants.Dynamic.D1ReadySchedule
