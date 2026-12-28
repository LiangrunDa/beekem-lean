module

public import Proofs.BeeKEMVariants.D1.Index.ReadySchedulePrevious

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

theorem new_round (main : Main g o) (fa : Fresh g a) (fb : Fresh g b) (ab : a ≠ b) :
    ∃ h K, Steps o g h 6 (partners o a b (g.count o o)) ∧ h.count o o = g.count o o + 3 ∧
      h.count o a = 2 ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Pure g (g.inbox o) h K ∧ K ⊆ h.inbox o ∧ Couple h o a b K ∧
      ∀ z, z ≠ o → z ≠ a → z ≠ b → Still g h z := by
  have oa : o ≠ a := fun eq ↦ fa.absent main.sub (main.inside _ (by simp [eq]))
  have ob : o ≠ b := fun eq ↦ fb.absent main.sub (main.inside _ (by simp [eq]))
  obtain ⟨t,H,left⟩ := enrol o main rfl (Finset.mem_singleton_self o) fa (by simp) (Ne.symm oa)
  have unused := (left.still b (Ne.symm ob) (Ne.symm ab)).fresh fb
  have size : ({a,o} : Finset U).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨f,K,right⟩ := enrol o left.front left.newcomer
    (Finset.mem_insert_self ..) unused size (Ne.symm ob)
  have same : f.inbox o = H := (right.still o oa ob).box.trans left.sponsor
  obtain ⟨l,get,box,front,rest,counts⟩ := right.follow o (by simp) same
  have atO : Front l (l.inbox o) {b,a,o} := by rw [box]; exact front
  obtain ⟨p,cut1,inc1,ext1,next,still1,more1⟩ := leave atO (by simp) (by simp) ob
  have small : Front p (p.inbox o) {a,o} := by
    simpa [Ne.symm ob,ob,Ne.symm ab,ab] using next
  obtain ⟨h,cut2,inc2,ext2,final,still2,more2⟩ := leave small (by simp) (by simp) oa
  have reach := left.mono.trans right.mono
  have extra := (get.trans cut1).trans cut2
  have finalView := reach.trans (Pure.same extra.later K)
  have move : Pure f K l (l.inbox o) := by rw [box]; exact .same get.later K
  have old : Couple f o a b K := ⟨right.sponsor,right.newcomer,right.front.toScene,ab⟩
  have first : t.count o a = 1 := by
    rw [left.count,ite_eq_right (Ne.symm oa),ite_eq_left rfl,fresh_count fa (Ne.symm oa)]
  have path := (left.run.trans right.run).trans extra
  rw [first] at path
  refine ⟨h,K,path,?_,?_,?_,
    reach.trans ((move.trans ext1).trans ext2),finalView, (move.trans (ext1.trans ext2)).sub,?_,?_⟩
  · rw [inc2,inc1,counts,right.count,left.count,ite_eq_right oa,ite_eq_left rfl,ite_eq_right ob,
      ite_eq_right oa]
  · have stable : h.inbox a = f.inbox a := by
      rw [still2 _ (Ne.symm oa),still1 _ (Ne.symm oa),(rest _ (Ne.symm oa)).box]
    rw [same_count extra.later stable,right.count,first,ite_eq_left rfl,ite_eq_right ab]
  · simpa [Main,Ne.symm oa,oa] using final
  · apply old.later extra.later
    · rw [still2 _ (Ne.symm oa),still1 _ (Ne.symm oa),(rest _ (Ne.symm oa)).box]
    rw [still2 _ (Ne.symm ob),still1 _ (Ne.symm ob),(rest _ (Ne.symm ob)).box]
  intro z zo za zb
  exact ((((left.still z zo za).trans (right.still z za zb)).trans
    (rest z zo)).trans (more1 z zo zb)).trans (more2 z zo za)

end BeeKEMVariants.Dynamic.D1ReadySchedule
