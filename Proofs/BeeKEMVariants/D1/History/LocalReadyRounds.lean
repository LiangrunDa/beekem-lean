module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyEnroll

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

abbrev Main (g : History U) (o : U) := Front g (g.inbox o) {o}

structure Old (g : History U) (K : View) (o x : U) (i : ℕ) : Prop where
  known : i ∈ g.seen
  event : g.event i = .update x
  skip : i ∉ K
  past : g.dag.past i ⊆ K
  pair : Scene g (g.dag.atEvent i) {x,o}

structure Couple (g : History U) (o a b : U) (K : View) : Prop where
  first : g.inbox a = K
  second : g.inbox b = K
  roster : Scene g K {b,a,o}
  apart : a ≠ b

theorem Old.pure (old : Old g K o x i) (ext : Pure g K h H) : Old h H o x i := by
  refine ⟨ext.le.seen old.known,(ext.le.event _ old.known).trans old.event,
    fun bad ↦ old.skip (ext.outside _ old.known bad),?_,?_⟩
  · rw [ext.le.past _ old.known]
    exact old.past.trans ext.sub
  rw [ext.le.atEvent old.known]
  exact old.pair.later ext.le

theorem Couple.later (c : Couple g o a b K) (ext : g.Extends h)
    (ha : h.inbox a = g.inbox a) (hb : h.inbox b = g.inbox b) : Couple h o a b K :=
  ⟨ha.trans c.first,hb.trans c.second,c.roster.later ext,c.apart⟩

theorem Scene.updated (base : Scene g K R) (box : g.inbox a = K) :
    Scene (g.publish (.update a)) (insert g.rank K) R := by
  have past : (g.publish (.update a)).dag.past g.rank = K := (g.publish_past _).trans box
  exact (base.later (g.publish_extends _)).rotate (Finset.mem_insert_self ..)
    (fun mem ↦ g.fresh (base.sub mem)) past.le (g.publish_event _)

theorem boot (o : U) :
    ∃ g, Route o (History.empty o) g 1 1 ∧ Main g o ∧ ∀ z, z ≠ o → Fresh g z := by
  let h := History.empty o
  have base : Front h ∅ ∅ := by
    refine ⟨⟨⟨Finset.empty_subset _,by simp [DAG.Closed],by simp,by simp⟩,?_⟩,?_,?_⟩
    · intro x hit
      obtain ⟨_,mem,_⟩ := after_drops (Roster.mem_members.mpr hit)
      contradiction
    · intro i hi; contradiction
    intro L sub _
    have eq : L = ∅ := Finset.subset_empty.mp sub
    rw [eq]
    have no : Roster.members h ∅ = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,mem,_⟩ := after_drops hx
      contradiction
    simp [no]
  have new (x : U) : Fresh h x := ⟨rfl,fun _ bad ↦ by contradiction⟩
  have add : Publish o h (.update o) (.join o) :=
    Policy.join_iff.mpr ⟨(new o).absent (h.sub o),.inl ⟨rfl,rfl⟩⟩
  refine ⟨h.publish (.join o),.publish add,?_,fun z ne ↦ (new z).publish ne (by nofun)⟩
  have front := base.join (x := o) rfl (new o).clean (by simp)
  rw [Main,show (h.publish (.join o)).inbox o = insert h.rank ∅ from h.publish_inbox (.join o)]
  exact front

theorem drop (front : Front g (g.inbox o) R) (inside : o ∈ R) (mem : x ∈ R) (ne : o ≠ x) :
    ∃ h, Route o g h 1 1 ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Front h (h.inbox o) (R.erase x) ∧
      (∀ z, z ≠ o → h.inbox z = g.inbox z) ∧
      (∀ z, z ≠ o → z ≠ x → Still g h z) := by
  have ok : Publish o g (.remove o x) (.remove o x) :=
    Policy.remove_iff.mpr ⟨front.inside _ inside,.inl (front.inside _ mem),ne,rfl⟩
  have box : (g.publish (.remove o x)).inbox o = insert g.rank (g.inbox o) :=
    g.publish_inbox (.remove o x)
  refine ⟨_,.publish ok,?_,?_,fun z zo ↦ g.publish_other _ zo,?_⟩
  · rw [box]; exact Pure.publish ..
  · rw [box]; exact front.remove rfl x
  intro z zo zx
  apply Still.publish _ _ _ zo
  simpa [Boundary.target,eq_comm] using zx

theorem prior_round (main : Main g o) (new : Fresh g x) :
    ∃ h i, Route o g h 4 6 ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Old h (h.inbox o) o x i ∧ ∀ z, z ≠ o → z ≠ x → Still g h z := by
  have ne : o ≠ x := fun eq ↦ new.absent main.sub (main.inside _ (by simp [eq]))
  obtain ⟨t,H,put⟩ := enroll o main rfl (Finset.mem_singleton_self o) new (by simp)
  let f := t.publish (.update x)
  have tick : Publish o t (.update x) (.update x) := by
    apply Policy.update_iff.mpr
    rw [put.newcomer]
    exact put.front.inside _ (Finset.mem_insert_self ..)
  have next : Route o t f 1 1 := .publish tick
  have box : f.inbox o = H := (t.publish_other (.update x) ne).trans put.sponsor
  have front : Front f (f.inbox o) {x,o} := by rw [box]; exact put.front.rotate x
  obtain ⟨h,cut,ext,last,_,quiet⟩ := drop front (by simp) (by simp) ne
  have chain : Pure t H f (f.inbox o) := by rw [box]; exact .same next.later _
  refine ⟨h,t.rank,(put.run.trans next).trans cut,?_,put.mono.trans (chain.trans ext),?_,?_⟩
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

theorem pair_round (main : Main g o) (fa : Fresh g a) (fb : Fresh g b) (ab : a ≠ b) :
    ∃ h K, Route o g h 6 12 ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Pure g (g.inbox o) h K ∧ Couple h o a b K ∧
      ∀ z, z ≠ o → z ≠ a → z ≠ b → Still g h z := by
  have oa : o ≠ a := fun eq ↦ fa.absent main.sub (main.inside _ (by simp [eq]))
  have ob : o ≠ b := fun eq ↦ fb.absent main.sub (main.inside _ (by simp [eq]))
  obtain ⟨t,H,left⟩ := enroll o main rfl (Finset.mem_singleton_self o) fa (by simp)
  have unused := (left.still b (Ne.symm ob) (Ne.symm ab)).fresh fb
  have size : ({a,o} : Finset U).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨f,K,right⟩ := enroll o left.front left.newcomer
    (Finset.mem_insert_self ..) unused size
  have same : f.inbox o = H := (right.still o oa ob).box.trans left.sponsor
  obtain ⟨l,get,box,front,rest⟩ := right.follow o (by simp) same
  have atO : Front l (l.inbox o) {b,a,o} := by rw [box]; exact front
  obtain ⟨p,cut1,ext1,next,still1,more1⟩ := drop atO (by simp) (by simp) ob
  have small : Front p (p.inbox o) {a,o} := by
    simpa [Ne.symm ob,ob,Ne.symm ab,ab] using next
  obtain ⟨h,cut2,ext2,final,still2,more2⟩ := drop small (by simp) (by simp) oa
  have reach := left.mono.trans right.mono
  have extra := (get.trans cut1).trans cut2
  have finalView := reach.trans (Pure.same extra.later K)
  have move : Pure f K l (l.inbox o) := by rw [box]; exact .same get.later K
  have old : Couple f o a b K := ⟨right.sponsor,right.newcomer,right.front.toScene,ab⟩
  refine ⟨h,K,(left.run.trans right.run).trans extra,?_,
    reach.trans ((move.trans ext1).trans ext2),finalView,?_,?_⟩
  · simpa [Main,Ne.symm oa,oa] using final
  · apply old.later extra.later
    · rw [still2 _ (Ne.symm oa),still1 _ (Ne.symm oa),(rest _ (Ne.symm oa)).box]
    rw [still2 _ (Ne.symm ob),still1 _ (Ne.symm ob),(rest _ (Ne.symm ob)).box]
  intro z zo za zb
  exact ((((left.still z zo za).trans (right.still z za zb)).trans
    (rest z zo)).trans (more1 z zo zb)).trans (more2 z zo za)

end BeeKEMVariants.Dynamic.D1LocalReady
