module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoLayout

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

def Fixed (u : U) (z : Message U P) := ¬ z.Adds u ∧ ¬ z.Removes u

def observe (u x : U) (d : Nat) (t : Tree U P) : State :=
  ⟨room u d t,t.key x ≠ none,Together u x d t⟩

theorem observe_skeleton (k : P.PK) (u x : U) (d : Nat) (t : Tree U P) :
    observe u x d (skeleton k t) = observe u x d t := by
  have near : Together u x d (skeleton k t) ↔ Together u x d t := by
    induction t with
    | node a c w ia ic =>
      simp only [skeleton,Together,Tree.key,Ne,Option.or_eq_none_iff,
        skeleton.depth,skeleton.key_none,ia,ic]
    | _ => exact Iff.rfl
  simp only [observe,room.erase,Ne,skeleton.key_none,near]

theorem observe_remove (ne : u ≠ x) (d : Nat) (t : Tree U P) :
    observe u x d (t.removeMember x) = (observe u x d t).drop := by
  have far : ¬ Together u x d (t.removeMember x) :=
    fun h ↦ h.live.2 (by simp [Tree.key_remove])
  simp [observe,State.drop,room.remove _ ne,Tree.key_remove,far]

structure Ready (u : U) (t : Tree U P) : Prop where
  fits : ∃ n, Fits t n
  packed : Packed t
  unique : t.Unique
  live : t.key u ≠ none

def layout (u : U) (d : Nat) (t : Tree U P) : Layout U := fun x ↦ observe u x d t

namespace Ready

variable {z : Message U P} {ms : List (Message U P)}

theorem one (h : Ready u t) (fixed : Fixed u z) : Ready u (Batch.applyOne t z) := by
  obtain ⟨n,fit⟩ := h.fits
  refine ⟨⟨_,fit.one z⟩,h.packed.one z,?_,?_⟩
  · cases z with
    | add =>
      rw [Batch.applyOne]
      split
      · exact Tree.unique_add h.unique ‹_› _
      · exact h.unique
    | remove => exact Tree.unique_remove h.unique _
    | update => exact unique_splice h.unique _ _ _
  · have live := h.live
    cases z with
    | add y =>
      have ne : u ≠ y := fixed.1
      rw [Batch.applyOne]
      split
      · rwa [Tree.key_add _ _ _ _ ‹_›,ite_eq_right ne]
      · exact live
    | remove y =>
      have ne : u ≠ y := fixed.2
      rwa [Batch.applyOne,Tree.key_remove,ite_eq_right ne]
    | update => rwa [Batch.applyOne,Ne,Tree.key_splice_none]

theorem observe_one (h : Ready u t) (fixed : Fixed u z) (d : Nat) :
    layout u d (Batch.applyOne t z) = Layout.one (layout u d t) z := by
  classical
  funext x
  cases z with
  | add y k =>
    have ne : u ≠ y := fixed.1
    rw [Batch.applyOne,Layout.one]
    by_cases out : t.key y = none
    · rw [ite_eq_left out]
      obtain ⟨_,fit⟩ := h.fits
      obtain ⟨less,near⟩ := room.add fit.perfect h.packed h.unique fit.space h.live out ne k d
      by_cases same : x = y
      · subst x
        simp [layout,observe,State.join,less,near,Tree.key_add t y y k out,out]
      · simp [layout,observe,State.consume,less,Together.add t k ne same,
          Tree.key_add t y x k out,out,same]
    · rw [ite_eq_right out]
      by_cases same : x = y
      · subst x
        simp [layout,observe,State.join,out]
      · simp [layout,observe,out,same]
  | remove y =>
    have ne : u ≠ y := fixed.2
    rw [Batch.applyOne,Layout.one]
    by_cases same : x = y
    · subst x
      rw [ite_eq_left rfl]
      exact observe_remove ne _ _
    · simp only [layout,observe,ite_eq_right same,room.remove _ ne,
        Tree.key_remove,Together.remove t ne same]
  | update y a e =>
    rw [Batch.applyOne,Layout.one,layout,← observe_skeleton a.personal,skeleton.splice,
      observe_skeleton]
    rfl

theorem pass (h : Ready u t) (fixed : ∀ z ∈ ms, Fixed u z) (d : Nat) :
    Ready u (Batch.pass t ms) ∧ layout u d (Batch.pass t ms) = Layout.pass (layout u d t) ms := by
  induction ms generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons z ms ih =>
    have one := fixed z List.mem_cons_self
    obtain ⟨next,same⟩ := ih (h.one one) (fun w hz ↦ fixed w (List.mem_cons_of_mem _ hz))
    rw [h.observe_one one d] at same
    exact ⟨next,same⟩

end Ready

end Proofs.BeeKEM.Security.Proximity
