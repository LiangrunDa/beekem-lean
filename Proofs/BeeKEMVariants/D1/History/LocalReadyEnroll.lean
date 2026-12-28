module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyFront

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

structure Pure (g : History U) (K : View) (h : History U) (H : View) : Prop where
  le : g.Extends h
  sub : K ⊆ H
  outside : ∀ i ∈ g.seen, i ∈ H → i ∈ K

omit [DecidableEq U] in
theorem Pure.trans (left : Pure g K h H) (right : Pure h H f F) : Pure g K f F :=
  ⟨left.le.trans right.le,left.sub.trans right.sub,fun i hi mem ↦
    left.outside i hi (right.outside i (left.le.seen hi) mem)⟩

omit [DecidableEq U] in
theorem Pure.same (le : g.Extends h) (K : View) : Pure g K h K :=
  ⟨le,Finset.Subset.refl _,fun _ _ ↦ id⟩

theorem Pure.publish (g : History U) (e : Event U) (K : View) :
    Pure g K (g.publish e) (insert g.rank K) :=
  ⟨g.publish_extends e,Finset.subset_insert ..,fun _ hi mem ↦
    (Finset.mem_insert.mp mem).resolve_left (g.before hi).ne⟩

omit [DecidableEq U] in
theorem Stock.pure (stock : Stock g K u) (ext : Pure g K h H) : Stock h H u :=
  ⟨(stock.later ext.le).known,(stock.later ext.le).old,
    fun j mem ↦ stock.free j (ext.outside _ (stock.known j) mem),
    fun j ↦ ((stock.later ext.le).full j).trans ext.sub⟩

theorem synced (mem : i ∈ g.seen) (past : g.dag.past i = K) (box : g.inbox x = K)
    (live : In g (insert i K) x) : Ready g i x ∧ (g.receive x i).inbox x = insert i K := by
  subst K
  have sub : g.dag.past i ⊆ g.inbox x := box.ge
  refine ⟨ready_of_full mem ?_ sub ?_,(receive_full mem sub).trans (by rw [box])⟩
  · rw [box]
    exact g.dag.not_past _
  rw [box]
  exact live

theorem follow_two (o : U) (base : Front g (insert j (insert i K)) R)
    (hi : i ∈ g.seen) (pi : g.dag.past i = K)
    (hj : j ∈ g.seen) (pj : g.dag.past j = insert i K)
    (first : In g (insert i K) x) (keep : x ∈ R) (box : g.inbox x = K) :
    ∃ h, Route o g h 0 2 ∧ h.inbox x = insert j (insert i K) ∧
      Front h (insert j (insert i K)) R ∧ ∀ z, z ≠ x → Still g h z := by
  obtain ⟨one,old⟩ := synced hi pi box first
  obtain ⟨two,last⟩ := synced (g := g.receive x i) hj pj old (base.inside _ keep)
  exact ⟨_,(Route.receive one).trans (.receive two),last,
    (base.receive x i).receive x j,fun z ne ↦
      (Still.receive g x z i ne).trans (Still.receive _ x z j ne)⟩

structure Enrolled (o : U) (g : History U) (K : View) (R : Finset U)
    (a x : U) (h : History U) (H : View) : Prop where
  run : Route o g h 2 4
  mono : Pure g K h H
  front : Front h H (insert x R)
  sponsor : h.inbox a = H
  newcomer : h.inbox x = H
  still : ∀ z, z ≠ a → z ≠ x → Still g h z
  follow : ∀ y ∈ R, h.inbox y = K →
    ∃ f, Route o h f 0 2 ∧ f.inbox y = H ∧ Front f H (insert x R) ∧ ∀ z, z ≠ y → Still h f z

theorem enroll (o : U) (base : Front g K R) (box : g.inbox a = K)
    (inside : a ∈ R) (new : Fresh g x) (bound : R.card ≤ 2) :
    ∃ h H, Enrolled o g K R a x h H := by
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
  refine ⟨f,L,⟨(((Route.publish grant).trans (.receive pay)).trans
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

end BeeKEMVariants.Dynamic.D1LocalReady
