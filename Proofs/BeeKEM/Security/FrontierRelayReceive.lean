module

public import Proofs.BeeKEM.Security.FrontierRelay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay

open Finset

variable {U : Type} [DecidableEq U] {P : Suite} {g : Group U P}
    {v : BeeKEM.Sample U P} {s R : View} {b : U}

theorem Recorded.expose (old : Recorded v s b R) :
    ∃ R' : View, R ⊆ R' ∧ R'.card ≤ R.card + 1 ∧ ∀ x j, Latest v s x j → j ∈ R' := by
  by_cases h : ∃ j, Latest v s b j
  · obtain ⟨l,last⟩ := h
    refine ⟨insert l R,subset_insert _ _,card_insert_le _ _,?_⟩
    intro x j hj
    by_cases eq : x = b
    · subst x
      exact mem_insert.mpr (.inl (hj.unique last))
    exact mem_insert_of_mem (old x eq j hj)
  refine ⟨R,Subset.refl _,Nat.le_succ _,?_⟩
  exact fun x j hj ↦ old x (fun eq ↦ h ⟨j,eq ▸ hj⟩) j hj

theorem receive (old : Ready g R) (x : U) (e : Nat) (he : e ∈ g.whole.seen) :
    ∃ R' : View, R'.card ≤ R.card + 1 ∧ Ready (g.receive x e he) R' := by
  obtain ⟨R',sub,size,all⟩ := (old.2 e he).expose
  refine ⟨R',size,?_,fun l hl ↦ (old.2 l hl).mono sub⟩
  intro y b ne j last
  change Latest g.whole (g.merge x e y) b j at last
  have orig := g.inbox_merge x e y
  by_cases prev : j ∈ g.inbox y
  · exact sub (old.1 y b ne j (last.restrict orig prev))
  rw [Group.merge] at last
  split at last
  · exact all b j (last.restrict subset_union_right ((mem_union.mp last.1).resolve_left prev))
  exact (prev last.1).elim

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay
