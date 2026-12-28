module

public import Proofs.BeeKEMVariants.D1.History.ResidentEnroll

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

theorem former_round (stable : Resident g o) (main : Main g o) (new : Fresh g x) :
    ∃ h i, Resident h o ∧ h.seen ⊆ h.inbox o ∪ insert i g.seen ∧
      Route o g h 4 6 ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Old h (h.inbox o) o x i ∧ ∀ z, z ≠ o → z ≠ x → Still g h z := by
  have ne : o ≠ x := fun eq ↦ new.absent main.sub (main.inside _ (by simp [eq]))
  obtain ⟨t,H,base,both,put⟩ := bring stable ne.symm main rfl (Finset.mem_singleton_self o) new (by simp)
  let f := t.publish (.update x)
  have tick : Publish o t (.update x) (.update x) := by
    apply Policy.update_iff.mpr
    rw [put.newcomer]
    exact put.front.inside _ (Finset.mem_insert_self ..)
  have next : Route o t f 1 1 := .publish tick
  have box : f.inbox o = H := (t.publish_other (.update x) ne).trans put.sponsor
  have front : Front f (f.inbox o) {x,o} := by rw [box]; exact put.front.rotate x
  have kept : Resident f o := base.publish _ (by simpa [Event.row] using ne.symm) (by nofun)
  obtain ⟨h,resident,extra,cut,ext,last,_,quiet⟩ := discharge kept front (by simp) (by simp) ne
  have chain : Pure t H f (f.inbox o) := by rw [box]; exact .same next.later _
  have mid : f.seen ⊆ f.inbox o ∪ insert t.rank g.seen := by
    rw [box,Finset.union_insert]
    exact Finset.insert_subset_insert _ both
  refine ⟨h,t.rank,resident,tracked ext.sub mid extra,(put.run.trans next).trans cut,?_,put.mono.trans (chain.trans ext),?_,?_⟩
  · simpa [Main,Ne.symm ne,ne] using last
  · apply Old.pure _ ext
    rw [box]
    have past : f.dag.past t.rank = H := (t.publish_past _).trans put.newcomer
    refine ⟨Finset.mem_insert_self ..,t.publish_event _,fun bad ↦ t.fresh (put.front.sub bad),
      past.le,?_⟩
    rw [DAG.atEvent,past]
    exact put.front.toScene.updated put.newcomer
  intro z zo zx
  exact ((put.still z zo zx).trans (Still.publish _ _ (.update x) zx (by nofun))).trans
    (quiet z zo zx)

theorem current_round (stable : Resident g o) (main : Main g o) (fa : Fresh g a) (fb : Fresh g b) (ab : a ≠ b) :
    ∃ h K, Resident h o ∧ h.seen ⊆ h.inbox o ∪ g.seen ∧
      Route o g h 6 12 ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Pure g (g.inbox o) h K ∧ K ⊆ h.inbox o ∧ Couple h o a b K ∧
      ∀ z, z ≠ o → z ≠ a → z ≠ b → Still g h z := by
  have oa : o ≠ a := fun eq ↦ fa.absent main.sub (main.inside _ (by simp [eq]))
  have ob : o ≠ b := fun eq ↦ fb.absent main.sub (main.inside _ (by simp [eq]))
  obtain ⟨t,H,first,all1,left⟩ := bring stable oa.symm main rfl (Finset.mem_singleton_self o) fa (by simp)
  have unused := (left.still b (Ne.symm ob) (Ne.symm ab)).fresh fb
  have size : ({a,o} : Finset U).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨f,K,second,all2,right⟩ := bring first ob.symm left.front left.newcomer
    (Finset.mem_insert_self ..) unused size
  have same : f.inbox o = H := (right.still o oa ob).box.trans left.sponsor
  obtain ⟨l,get,box,front,rest⟩ := right.follow o (by simp) same
  have atO : Front l (l.inbox o) {b,a,o} := by rw [box]; exact front
  obtain ⟨p,third,all3,cut1,ext1,next,still1,more1⟩ :=
    discharge (second.maintain get) atO (by simp) (by simp) ob
  have small : Front p (p.inbox o) {a,o} := by
    simpa [Ne.symm ob,ob,Ne.symm ab,ab] using next
  obtain ⟨h,fourth,all4,cut2,ext2,final,still2,more2⟩ := discharge third small (by simp) (by simp) oa
  have reach := left.mono.trans right.mono
  have extra := (get.trans cut1).trans cut2
  have finalView := reach.trans (Pure.same extra.later K)
  have move : Pure f K l (l.inbox o) := by rw [box]; exact .same get.later K
  have old : Couple f o a b K := ⟨right.sponsor,right.newcomer,right.front.toScene,ab⟩
  have upto : l.seen ⊆ l.inbox o ∪ g.seen := by
    rw [free_run get rfl,box]
    exact tracked right.mono.sub all1 all2
  have done := tracked ext2.sub (tracked ext1.sub upto all3) all4
  refine ⟨h,K,fourth,done,(left.run.trans right.run).trans extra,?_,
    reach.trans ((move.trans ext1).trans ext2),finalView, (move.trans (ext1.trans ext2)).sub,?_,?_⟩
  · simpa [Main,Ne.symm oa,oa] using final
  · apply old.later extra.later
    · rw [still2 _ (Ne.symm oa),still1 _ (Ne.symm oa),(rest _ (Ne.symm oa)).box]
    rw [still2 _ (Ne.symm ob),still1 _ (Ne.symm ob),(rest _ (Ne.symm ob)).box]
  intro z zo za zb
  exact ((((left.still z zo za).trans (right.still z za zb)).trans
    (rest z zo)).trans (more1 z zo zb)).trans (more2 z zo za)

end BeeKEMVariants.Dynamic.D1Resident
