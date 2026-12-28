module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichRim

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Frequent

variable [DecidableEq V] {C : X → Finset V} {S T U : Finset V} {l : Nat}

open Phase.Learning.BatchFit.Prune.Filtered

def Limited (C : X → Finset V) (A : Finset X) (e d : Nat) :=
  ∀ S : Finset V, S.card = d+1 → ¬Rich C A e S

theorem limited_iff :
    Limited C A e d ↔ ∀ S : Finset V, S.card = d+1 →
      ∃ U ⊆ S, (cell C A S U).card ≤ e := by
  refine ⟨fun ok S eq ↦ rare (ok S eq),?_⟩
  intro ok S eq rich
  obtain ⟨U,sub,le⟩ := ok S eq
  exact (rich U sub).not_ge le

theorem Limited.size (ok : Limited C A e d) (yes : Rich C A e S) : S.card ≤ d := by
  by_contra! lt
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq lt
  exact ok T eq (yes.down sub)

variable [Fintype V]

theorem Limited.count (ok : Limited C A e d) :
    (many C A e).card ≤ VCD.bound (Fintype.card V) d := by
  refine VCD.sauer fun _ h ↦ ?_
  obtain ⟨T,m,sub⟩ := h.exists_superset
  exact (card_le_card sub).trans (ok.size (mem_many.mp m))

theorem Limited.trim [DecidableEq X] (ok : Limited C A e d) :
    ∃ B : Finset X, B ⊆ A ∧ B.card ≤ (Fintype.card V).choose (d+1) * e ∧
      ((A \ B).image C).card ≤ VCD.bound (Fintype.card V) d := by
  let F := powersetCard (d+1) (univ : Finset V)
  have low : ∀ S ∈ F, ¬Rich C A e S := fun S h ↦ ok S (mem_powersetCard.mp h).2
  obtain ⟨B,sub,le,never⟩ := avoid low
  rw [show F.card = _ from card_powersetCard _ _,card_univ] at le
  refine ⟨B,sub,le,VCD.sauer fun S yes ↦ ?_⟩
  by_contra! lt
  obtain ⟨T,inc,eq⟩ := exists_subset_card_eq lt
  exact never T (mem_powersetCard.mpr ⟨subset_univ _,eq⟩) (yes.mono_right inc)

end Frequent

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
