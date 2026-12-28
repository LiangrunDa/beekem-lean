module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleBlocks

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

structure Entry (o : U) (g : History U) (K : View) (R : Finset U)
    (a x : U) (h : History U) (H : View) : Prop where
  run : Steps o g h 2 (enter a x (g.count o a))
  mono : Pure g K h H
  front : Front h H (insert x R)
  sponsor : h.inbox a = H
  newcomer : h.inbox x = H
  count : ∀ z, h.count o z =
    (if z = a then g.count o z + 1 else g.count o z) + (if z = x then 1 else 0)
  still : ∀ z, z ≠ a → z ≠ x → Still g h z
  follow : ∀ y ∈ R, h.inbox y = K →
    ∃ f, Steps o h f 0 (replay a x y (g.count o a)) ∧ f.inbox y = H ∧
      Front f H (insert x R) ∧ (∀ z, z ≠ y → Still h f z) ∧ ∀ z, f.count o z = h.count o z

theorem enrol (o : U) (base : Front g K R) (box : g.inbox a = K)
    (inside : a ∈ R) (new : Fresh g x) (bound : R.card ≤ 2) (xo : x ≠ o) :
    ∃ h H, Entry o g K R a x h H := by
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
  have adr : p.index o a (g.count o a + 1) = some g.rank :=
    g.index_publish_new o (.grant a x)
  have zero : t.count o x = 0 := fresh_count (g := p) cleared xo
  have link : b.index o x 1 = some t.rank := by
    have receipt : b.index o x (t.count o x + 1) = some t.rank := t.index_publish_new o (.join x)
    rwa [zero] at receipt
  have reached : Steps o g f 2 (enter a x (g.count o a)) :=
    (((Steps.publish grant).trans (.receive pay adr)).trans (.publish join)).trans (.receive getA link)
  refine ⟨f,L,⟨reached,chain,after,boxA,boxX,?_,?_,?_⟩⟩
  · intro z
    simp only [f,b,t,p,History.count_receive,History.count_publish,Event.author]
    by_cases zx : z = x
    · subst z
      simp [Ne.symm ne]
    by_cases za : z = a
    · subst z
      simp [ne]
    simp [zx,za]
  · intro z za zx
    exact (((Still.publish g z (.grant a x) za (by nofun)).trans
      (Still.receive p x z g.rank zx)).trans (Still.publish t z (.join x) zx (by nofun))).trans
      (Still.receive b a z t.rank za)
  intro y hy syncedY
  have ext := (p.receive_extends x g.rank).trans ((t.publish_extends (.join x)).trans
    (b.receive_extends a t.rank))
  obtain ⟨one,first⟩ := synced (ext.seen ug) ((ext.past _ ug).trans pg) syncedY
    ((old.toScene.later ext).inside y hy)
  obtain ⟨two,second⟩ := synced (g := f.receive y g.rank) ub pb first
    (after.inside y (Finset.mem_insert_of_mem hy))
  have path : Steps o f ((f.receive y g.rank).receive y t.rank) 0 (replay a x y (g.count o a)) :=
    (Steps.receive one (ext.index_stable adr)).trans (Steps.receive two link)
  exact ⟨_,path,second,(after.receive y g.rank).receive y t.rank,
    fun z ne ↦ (Still.receive f y z g.rank ne).trans (Still.receive _ y z t.rank ne),fun _ ↦ rfl⟩

end BeeKEMVariants.Dynamic.D1ReadySchedule
