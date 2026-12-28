module

public import Proofs.BeeKEMVariants.D1.Index.ReadySchedulePair

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

omit [DecidableEq U] in
theorem past_cons (o : U) (xs : Fin (w+1) → U) (c : ℕ) :
    past o xs c = previous o (xs 0) c ++ past o (fun i : Fin w ↦ xs i.succ) (c+2) := by
  rw [past,List.finRange_succ,List.flatMap_cons,List.flatMap_map,past]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,Fin.val_succ,Nat.mul_succ]
  congr 2
  funext i
  rw [show c + (2*i.val+2) = c+2+2*i.val by omega]

theorem old_sequence (main : Main g o) (xs : Fin w → U) (unique : Function.Injective xs)
    (fresh : ∀ j, Fresh g (xs j)) :
    ∃ h, ∃ u : Fin w ↪ ℕ, Steps o g h (4*w) (past o xs (g.count o o)) ∧
      h.count o o = g.count o o + 2*w ∧ Main h o ∧
      Pure g (g.inbox o) h (h.inbox o) ∧ (∀ j, Old h (h.inbox o) o (xs j) (u j)) ∧
      (∀ j, h.index o (xs j) 2 = some (u j)) ∧ (∀ j, u j = g.rank+2+4*j.val) ∧
      ∀ z, z ≠ o → (∀ i, z ≠ xs i) → Still g h z := by
  induction w generalizing g with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨g,⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩,.nil _,rfl,main,.same (.refl _) _,
      fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun z _ _ ↦ .refl _ z⟩
  | succ w ih =>
    obtain ⟨t,one,inc,first,ext,old,address,rest⟩ := old_round main (fresh 0)
    let ys : Fin w → U := fun j ↦ xs j.succ
    have inj : Function.Injective ys := fun _ _ eq ↦ Fin.succ_injective _ (unique eq)
    have ready (j : Fin w) : Fresh t (ys j) := by
      have ne : ys j ≠ o := fun eq ↦ (fresh j.succ).absent main.sub
        (main.inside _ (Finset.mem_singleton.mpr eq))
      have other : ys j ≠ xs 0 := fun eq ↦ Fin.succ_ne_zero j (unique eq)
      exact (rest _ ne other).fresh (fresh j.succ)
    obtain ⟨h,u,tail,further,last,more,others,places,times,untouched⟩ := ih first ys inj ready
    let ids : Fin (w+1) → ℕ := Fin.cons (g.rank+2) u
    have seen (j : Fin (w+1)) : Old h (h.inbox o) o (xs j) (ids j) := by
      cases j using Fin.cases with
      | zero => exact old.pure more
      | succ j => exact others j
    have different : Function.Injective ids := by
      intro j k eq
      apply unique
      exact Event.update.inj ((seen j).event.symm.trans
        ((congrArg h.event eq).trans (seen k).event))
    refine ⟨h,⟨ids,different⟩,?_,?_,last,ext.trans more,seen,?_,?_,?_⟩
    · rw [Nat.mul_succ,Nat.add_comm _ 4,past_cons,← inc]
      exact one.trans tail
    · omega
    · intro j
      cases j using Fin.cases with
      | zero => exact more.le.index_stable address
      | succ j => exact places j
    · intro j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change u j = g.rank + 2 + 4*(j.val+1)
        rw [times,one.trace.rank]
        omega
    intro z zo zx
    exact (rest z zo (zx 0)).trans (untouched z zo (fun j ↦ zx j.succ))

end BeeKEMVariants.Dynamic.D1ReadySchedule
