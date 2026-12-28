module

public import Proofs.BeeKEMVariants.D1.History.ResidentStable

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

theorem bring (stable : Resident g o) (nonroot : x ≠ o) (base : Front g K R) (box : g.inbox a = K)
    (inside : a ∈ R) (new : Fresh g x) (bound : R.card ≤ 2) :
    ∃ h H, Resident h o ∧ h.seen ⊆ H ∪ g.seen ∧ Enrolled o g K R a x h H := by
  let p := g.publish (.grant a x)
  let t := p.receive x g.rank
  let b := t.publish (.join x)
  let f := b.receive a t.rank
  let H := insert g.rank K
  let L := insert t.rank H
  have absent := new.absent base.sub
  have ne : a ≠ x := fun eq ↦ absent (base.inside _ (eq ▸ inside))
  have grant : Publish o g (.add a x) (.grant a x) := by
    apply Policy.grant_iff.mpr
    rw [box]
    exact ⟨base.inside _ inside,absent,ne,rfl⟩
  obtain ⟨pay,blank,auth⟩ := invite base box inside new
  have old : Front p H R := base.grant box x
  have same : Front t H R := old.receive _ _
  have pg : p.dag.past g.rank = K := (g.publish_past _).trans box
  have ug : g.rank ∈ p.seen := Finset.mem_insert_self ..
  have cleared : Fresh p x := new.publish (Ne.symm ne) (by nofun)
  have mine : t.inbox x = H := by
    rw [History.receive_inbox _ _ _ ug,blank,Finset.empty_union,DAG.atEvent,pg]
  have join : Publish o t (.update x) (.join x) := by
    apply Policy.join_iff.mpr
    rw [mine]
    exact ⟨cleared.absent old.sub,.inr (decide_eq_true ⟨g.rank,Finset.mem_insert_self ..,auth⟩)⟩
  have sponsor : t.inbox a = H := by
    rw [History.receive_other _ _ _ ne]
    change (g.publish (.grant a x)).inbox (Event.grant a x).author = _
    rw [History.publish_inbox,show (Event.grant a x).author = a from rfl,box]
  have joined : Front b L (insert x R) := same.join mine (cleared.clean.shrink old.sub) bound
  have sameA : b.inbox a = H := (t.publish_other _ ne).trans sponsor
  have pb : b.dag.past t.rank = H := (t.publish_past _).trans mine
  have ub : t.rank ∈ b.seen := Finset.mem_insert_self ..
  obtain ⟨getA,boxA⟩ := synced ub pb sameA (joined.inside a (Finset.mem_insert_of_mem inside))
  have after : Front f L (insert x R) := joined.receive _ _
  have boxX : f.inbox x = L := by
    rw [History.receive_other _ _ _ (Ne.symm ne)]
    change (t.publish (.join x)).inbox (Event.join x).author = _
    rw [History.publish_inbox,show (Event.join x).author = x from rfl,mine]
  have chain : Pure g K f L :=
    (((Pure.publish g (.grant a x) K).trans (.same (p.receive_extends x g.rank) H)).trans
      (.publish t (.join x) H)).trans (.same (b.receive_extends a t.rank) L)
  have kept : Resident p o := stable.publish _ (by nofun) (by nofun)
  have live : Resident b o := (kept.receive _ _).publish _
    (by simpa [Event.row] using nonroot) (by nofun)
  have all : f.seen ⊆ L ∪ g.seen := by
    change insert t.rank (insert g.rank g.seen) ⊆ insert t.rank (insert g.rank K) ∪ g.seen
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_union] at hi ⊢
    tauto
  refine ⟨f,L,live.receive _ _,all,⟨(((Route.publish grant).trans (.receive pay)).trans
    (.publish join)).trans (.receive getA),chain,after,boxA,boxX,?_,?_⟩⟩
  · intro z za zx
    exact (((Still.publish g z (.grant a x) za (by nofun)).trans
      (Still.receive p x z g.rank zx)).trans (Still.publish t z (.join x) zx (by nofun))).trans
      (Still.receive b a z t.rank za)
  intro y hy syncedY
  have ext := (p.receive_extends x g.rank).trans ((t.publish_extends (.join x)).trans
    (b.receive_extends a t.rank))
  exact follow_two o after (ext.seen ug) ((ext.past _ ug).trans pg) ub pb
    ((old.toScene.later ext).inside y hy) (Finset.mem_insert_of_mem hy) syncedY

theorem discharge (stable : Resident g o) (front : Front g (g.inbox o) R) (inside : o ∈ R) (mem : x ∈ R) (ne : o ≠ x) :
    ∃ h, Resident h o ∧ h.seen ⊆ h.inbox o ∪ g.seen ∧ Route o g h 1 1 ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Front h (h.inbox o) (R.erase x) ∧
      (∀ z, z ≠ o → h.inbox z = g.inbox z) ∧
      (∀ z, z ≠ o → z ≠ x → Still g h z) := by
  have ok : Publish o g (.remove o x) (.remove o x) :=
    Policy.remove_iff.mpr ⟨front.inside _ inside,.inl (front.inside _ mem),ne,rfl⟩
  have box : (g.publish (.remove o x)).inbox o = insert g.rank (g.inbox o) :=
    g.publish_inbox (.remove o x)
  refine ⟨_,stable.publish _ (by nofun) (by simpa [Boundary.target] using ne.symm),?_,.publish ok,?_,?_,fun z zo ↦ g.publish_other _ zo,?_⟩
  · rw [box,History.publish_seen,Finset.insert_union]
    exact Finset.insert_subset_insert _ Finset.subset_union_right
  · rw [box]; exact Pure.publish ..
  · rw [box]; exact front.remove rfl x
  intro z zo zx
  apply Still.publish _ _ _ zo
  simpa [Boundary.target,eq_comm] using zx

theorem free_run (path : Route o g h i j) (silent : i = 0) : h.seen = g.seen := by
  induction path with
  | nil | receive => rfl
  | publish => contradiction
  | trans _ _ l r => exact (r (by omega)).trans (l (by omega))

omit [DecidableEq U] in
theorem tracked (sub : K ⊆ H) (first : g.seen ⊆ K ∪ L) (more : h.seen ⊆ H ∪ g.seen) :
    h.seen ⊆ H ∪ L := by
  intro j hj
  rcases Finset.mem_union.mp (more hj) with mem | old
  · exact Finset.mem_union_left _ mem
  exact Finset.union_subset_union sub (Finset.Subset.refl _) (first old)

end BeeKEMVariants.Dynamic.D1Resident
