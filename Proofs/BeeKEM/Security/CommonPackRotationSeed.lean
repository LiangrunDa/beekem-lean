module

public import Proofs.BeeKEM.Security.CommonPackRotation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open Live.Wave Live.Growing

variable {U : Type} {P : Suite} {e : Nat} {a : U} {xs us : List U}
    {g : Public.Group U P}

structure Line (g : Public.Group U P) (e : Nat) : Prop where
  pos : 1 ≤ e
  rank : g.rank = e
  seen : g.seen = past e
  order : ∀ i ∈ g.seen, g.net.dag.past i = past i

variable [DecidableEq U]

theorem Line.next (h : Line g e) (sync : g.inbox a = g.seen) (msg : Message U P)
    (ys : List U) : Line (posted g a msg ys) (e+1) := by
  have new : insert e g.seen = past (e+1) := by
    rw [h.seen,past,past,Nat.Ico_succ_right_eq_insert_Ico h.pos]
  refine ⟨Nat.succ_pos _,(posted.rank ..).trans (congrArg Nat.succ h.rank),?_,?_⟩
  · rw [posted.seen,h.rank,new]
  intro i mem
  rw [posted.seen] at mem
  rcases Finset.mem_insert.mp mem with rfl | old
  · rw [posted.net]
    have pastNew : (g.publish a msg).net.dag.past g.rank = g.inbox a := parents_new _ _ _
    rw [pastNew,sync,h.seen,h.rank]
  exact (posted.unchanged _ _ _ _ old).1.trans (h.order i old)

structure Sync (us : List U) (count : U → Nat) (e : Nat) (g : Public.Group U P)
    (spent : Finset (U × Nat)) : Prop extends Line g e where
  distinct : us.Nodup
  member : ∀ u ∈ us, (g.net.materialize g.seen).Member u
  same : ∀ u ∈ us, g.inbox u = g.seen
  counts : ∀ u, g.count u = count u
  covered : ∀ u c, (u,c) ∈ spent → c ≤ count u

variable (I : Public.Inputs U P) (k : Nat)

theorem start (good : (a :: xs).Nodup) :
    ∃ d, Run I k (none,∅) (Wave.setup a xs) (some d,∅) (invitations a xs) ∧
      Leader a xs d ∧ Line d (xs.length+1) := by
  induction xs with
  | nil =>
    refine ⟨_,Run.one rfl rfl,Leader.create a (I.initial a),?_,?_,?_,?_⟩
    · exact le_rfl
    · exact rfl
    · exact (Finset.Ico_eq_empty_of_le le_rfl).symm
    · exact fun i hi ↦ (Finset.notMem_empty i hi).elim
  | cons x xs ih =>
    have fresh := List.nodup_cons.mp good
    have rest := List.nodup_cons.mp fresh.2
    have old : (a :: xs).Nodup := List.nodup_cons.mpr
      ⟨fun mem ↦ fresh.1 (List.mem_cons_of_mem _ mem),rest.2⟩
    have out : x ∉ a :: xs := by
      intro mem
      exact (List.mem_cons.mp mem).elim
        (fun eq ↦ fresh.1 (eq ▸ List.mem_cons_self)) rest.1
    obtain ⟨d,run,ready,line⟩ := ih old
    obtain ⟨_,after,final,rfl⟩ := invite I k ready line.rank out
    exact ⟨_,run.append after,final,line.next (ready.sync _ List.mem_cons_self) _ _⟩

theorem setup (good : (a :: xs).Nodup) :
    ∃ d, Run I k (none,∅) (Wave.setup a xs) (some d,∅) (invitations a xs) ∧
      Sync (a :: xs) (initial a xs.length) (xs.length+1) d ∅ := by
  obtain ⟨d,run,ready,line⟩ := start I k good
  refine ⟨d,run,line,good,fun u hu ↦ (ready.members u).mpr hu,ready.sync,?_,
    fun _ _ mem ↦ (Finset.notMem_empty _ mem).elim⟩
  intro u
  rw [initial]
  split
  · subst u
    exact ready.count.trans line.rank
  · exact ready.others u ‹_›

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
