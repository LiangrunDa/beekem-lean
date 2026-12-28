module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {ms : List (Message U P)}

theorem skip_full (no : room u d t = 0) (out : t.key y = none) (k : P.PK) :
    Layout.Before (layout u d t) (Layout.one (layout u d t) (.add y k)) := by
  classical
  intro x
  rw [Layout.one]
  by_cases same : x = y
  · subst x
    have miss : ¬ (layout u d t y).member := fun yes ↦ yes out
    have far : ¬ (layout u d t y).near := fun yes ↦ (show Together u y d t from yes).live.2 out
    have zero : (layout u d t y).free = 0 := no
    rw [ite_eq_left rfl,State.join,ite_eq_right miss]
    exact ⟨by simp [zero],fun _ ↦ trivial,fun yes ↦ (far yes).elim,fun _ h _ ↦ h⟩
  · have miss : ¬ (layout u d t y).member := fun yes ↦ yes out
    rw [ite_eq_right same,ite_eq_right miss]
    have eq : (layout u d t x).consume = layout u d t x := by
      simp [layout,observe,State.consume,no]
    rw [eq]
    exact State.Before.refl _

theorem stay_near (near : Together u y d t)
    (fixed : ∀ z ∈ ms, Fixed u z) (last : ∀ z ∈ ms, ¬ z.Removes y) :
    Together u y d (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact near
  | cons z ms ih =>
    have old := fixed z List.mem_cons_self
    have keep := last z List.mem_cons_self
    refine ih (t := Batch.applyOne t z) ?_ (fun w hw ↦ fixed _ (List.mem_cons_of_mem _ hw))
      (fun w hw ↦ last _ (List.mem_cons_of_mem _ hw))
    by_cases newY : z.Adds y
    · cases z with
      | add a =>
        obtain rfl : y = a := newY
        rw [Batch.applyOne,ite_eq_right near.live.2]
        exact near
      | _ => contradiction
    exact near.one old.1 newY old.2 keep

theorem transfer (base : Ready u t) (next : Ready u b)
    (fixed : ∀ z ∈ ms, Fixed u z)
    (le : Layout.Before (layout u d t) (layout u d b))
    (near : Together u x d (Batch.pass t ms)) :
    Together u x d (Batch.pass b ms) := by
  have cmp := le.pass ms
  rw [← (base.pass fixed d).2,← (next.pass fixed d).2] at cmp
  exact (cmp x).near near

end Proofs.BeeKEM.Security.Proximity
