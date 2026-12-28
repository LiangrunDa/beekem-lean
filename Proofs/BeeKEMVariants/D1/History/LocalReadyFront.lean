module

public import Proofs.BeeKEMVariants.D1.History.LocalReadySmall

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

structure Fresh (g : History U) (x : U) : Prop where
  box : g.inbox x = ∅
  clean : Clean g g.seen x

theorem Fresh.absent (new : Fresh g x) (sub : K ⊆ g.seen) : ¬ In g K x := by
  intro hit
  obtain ⟨i,mem,join,_⟩ := after_drops (Roster.mem_members.mpr hit)
  have mine := g.mine i (sub mem)
  rw [join,Event.author,new.box] at mine
  contradiction

theorem Fresh.publish (new : Fresh g x) (other : x ≠ e.author)
    (keep : Boundary.target e ≠ some x) : Fresh (g.publish e) x := by
  refine ⟨(g.publish_other e other).trans new.box,?_⟩
  rw [History.publish_seen]
  exact (new.clean.later (g.publish_extends e) (Finset.Subset.refl _)).push
    (by rwa [History.publish_event])

theorem Fresh.receive (new : Fresh g x) (ne : x ≠ a) (i : ℕ) :
    Fresh (g.receive a i) x := ⟨(g.receive_other a i ne).trans new.box,new.clean⟩

structure Still (g h : History U) (x : U) : Prop where
  box : h.inbox x = g.inbox x
  fresh : Fresh g x → Fresh h x

omit [DecidableEq U] in
theorem Still.refl (g : History U) (x : U) : Still g g x := ⟨rfl,id⟩

omit [DecidableEq U] in
theorem Still.trans (left : Still g h x) (right : Still h f x) : Still g f x :=
  ⟨right.box.trans left.box,right.fresh ∘ left.fresh⟩

theorem Still.publish (g : History U) (x : U) (e : Event U) (other : x ≠ e.author)
    (keep : Boundary.target e ≠ some x) : Still g (g.publish e) x :=
  ⟨g.publish_other e other,fun new ↦ new.publish other keep⟩

theorem Still.receive (g : History U) (a x : U) (i : ℕ) (ne : x ≠ a) :
    Still g (g.receive a i) x := ⟨g.receive_other a i ne,fun new ↦ new.receive ne i⟩

theorem Front.extend (base : Front g K R) (box : g.inbox e.author = K)
    {S : Finset U}
    (shape : ∀ x, x ∈ S ↔ (x ∈ R ∨ e = .join x) ∧ ¬ ∃ y, e = .remove y x)
    (clean : ∀ x ∈ S, Clean g K x) (bound : ∀ x, e = .join x → R.card ≤ 2) :
    Front (g.publish e) (insert g.rank K) S := by
  let h := g.publish e
  have ext := g.publish_extends e
  have atEvent : insert g.rank K = h.dag.atEvent g.rank := by
    rw [DAG.atEvent,History.publish_past,box]
  have now : g.rank ∈ h.seen := Finset.mem_insert_self ..
  have same (x : U) : In h (insert g.rank K) x ↔ x ∈ S := by
    rw [In,atEvent,History.publish_active,box,shape,← base.iff]
  refine ⟨⟨⟨?_,?_,fun x hx ↦ (same x).mpr hx,?_⟩,fun x hx ↦ (same x).mp hx⟩,?_,?_⟩
  · rw [atEvent]
    exact h.dag.event_subset h.closed now
  · rw [atEvent]
    exact h.dag.event_closed _
  · intro x hx
    apply ((clean x hx).later ext base.sub).push
    rw [History.publish_event]
    exact fun bad ↦ ((shape x).mp hx).2 (Boundary.target_eq.mp bad)
  · intro i hi y eq
    rcases Finset.mem_insert.mp hi with rfl | old
    · exact Finset.mem_insert_self ..
    rw [ext.event i old] at eq
    exact Finset.mem_insert_of_mem (base.covers _ old _ eq)
  apply base.small.publish
  intro x eq
  have atX : g.inbox x = K := by rwa [eq] at box
  rw [atX,base.toScene.members]
  exact ⟨base.covers,bound x eq⟩

theorem Front.grant (base : Front g K R) (box : g.inbox a = K) (b : U) :
    Front (g.publish (.grant a b)) (insert g.rank K) R :=
  base.extend (e := .grant a b) (S := R) box (by simp) base.clean (by simp)

theorem Front.join (base : Front g K R) (box : g.inbox x = K)
    (clear : Clean g K x) (bound : R.card ≤ 2) :
    Front (g.publish (.join x)) (insert g.rank K) (insert x R) := by
  apply base.extend (e := .join x) (S := insert x R) box (by simp [or_comm,eq_comm]) _ (fun _ _ ↦ bound)
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hit
  · exact clear
  exact base.clean z hit

theorem Front.remove (base : Front g K R) (box : g.inbox a = K) (x : U) :
    Front (g.publish (.remove a x)) (insert g.rank K) (R.erase x) := by
  apply base.extend (e := .remove a x) (S := R.erase x) box _ (fun _ hit ↦ base.clean _ (Finset.mem_of_mem_erase hit)) (by simp)
  simp [and_comm,eq_comm]

theorem invite (base : Front g K R) (box : g.inbox a = K) (inside : a ∈ R)
    (new : Fresh g x) :
    let h := g.publish (.grant a x)
    Ready h g.rank x ∧ h.inbox x = ∅ ∧
      Policy.live h.dag h.event (insert g.rank K) x g.rank = true := by
  have absent := new.absent base.sub
  have ne : x ≠ a := fun eq ↦ absent (base.inside _ (eq.symm ▸ inside))
  let h := g.publish (.grant a x)
  have ext := g.publish_extends (.grant a x)
  have fresh : Fresh h x := new.publish ne (by nofun)
  have here : g.rank ∈ h.seen := Finset.mem_insert_self ..
  have prior : h.dag.past g.rank = K := (g.publish_past _).trans box
  have act : In h K a := (ext.active base.sub).mpr (base.inside _ inside)
  have out : ¬In h K x := fun p ↦ absent ((ext.active base.sub).mp p)
  have grow := base.grant box x
  have event : h.event g.rank = .grant a x := g.publish_event _
  have live : Policy.live h.dag h.event (insert g.rank K) x g.rank = true := by
    apply Policy.live_iff.mpr
    refine ⟨Finset.mem_insert_self ..,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [event]; rfl
    · rw [event]; exact Ne.symm ne
    · rw [event,prior]; exact act
    · rw [prior]; exact out
    · rw [event]; exact grow.inside _ inside
    · exact fresh.absent grow.sub
    intro j hj tests
    rw [prior]
    rcases Finset.mem_insert.mp hj with rfl | old
    · simp [event] at tests
    exact old
  refine ⟨?_,fresh.box,live⟩
  have paid : Policy.paid h.dag h.event (h.inbox x) x g.rank = true := by
    rw [Policy.paid,decide_eq_true_eq]
    intro j hj old
    exact (fresh.absent (h.dag.event_subset h.closed (h.closed _ here hj))
      (Policy.active_iff.mp old)).elim
  change Ready h _ _
  simp only [Ready,Policy.ready,here,fresh.box,Finset.notMem_empty,not_false_eq_true,
    and_self,decide_true,Bool.true_and,Finset.empty_union,DAG.atEvent,prior,live,Bool.true_or,
    Bool.and_true]
  rw [fresh.box] at paid
  rw [Bool.or_eq_true]
  exact .inr paid

end BeeKEMVariants.Dynamic.D1LocalReady
