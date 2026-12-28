module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Frequent

variable [DecidableEq V] {C : X → Finset V} {S T U : Finset V} {l : Nat}

def cell (C : X → Finset V) (A : Finset X) (S U : Finset V) : Finset X :=
  A.filter fun x ↦ C x ∩ S = U

theorem mem_cell : x ∈ cell C A S U ↔ x ∈ A ∧ C x ∩ S = U := mem_filter

def Rich (C : X → Finset V) (A : Finset X) (e : Nat) (S : Finset V) :=
  ∀ U ⊆ S, e < (cell C A S U).card

theorem restrict_cell (sub : T ⊆ S) (u : U ⊆ T) :
    cell C A S U ⊆ cell C A T U := by
  intro x h
  obtain ⟨mem,eq⟩ := mem_cell.mp h
  refine mem_cell.mpr ⟨mem,?_⟩
  calc
    _ = C x ∩ (S ∩ T) := by rw [inter_eq_right.mpr sub]
    _ = U := by rw [← inter_assoc,eq,inter_eq_left.mpr u]

theorem Rich.down (yes : Rich C A e S) (sub : T ⊆ S) : Rich C A e T :=
  fun U u ↦ (yes U (u.trans sub)).trans_le (card_le_card (restrict_cell sub u))

theorem Rich.lower (yes : Rich C A e S) (small : l ≤ e) : Rich C A l S :=
  fun U u ↦ small.trans_lt (yes U u)

theorem zero_iff : Rich C A 0 S ↔ (A.image C).Shatters S := by
  constructor
  · intro yes U h
    obtain ⟨x,m⟩ := card_pos.mp (yes U h)
    obtain ⟨mem,eq⟩ := mem_cell.mp m
    exact ⟨_,mem_image_of_mem _ mem,(inter_comm ..).trans eq⟩
  intro yes U h
  obtain ⟨T,m,eq⟩ := yes h
  obtain ⟨x,mem,rfl⟩ := mem_image.mp m
  exact card_pos.mpr ⟨x,mem_cell.mpr ⟨mem,(inter_comm ..).trans eq⟩⟩

theorem first (no : ¬ Rich C A e S) :
    ∃ T ⊆ S, ¬ Rich C A e T ∧ (T = ∅ ∨ ∃ U, Rich C A e U ∧ ∃ v, insert v U = T) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases non : S.Nonempty
    · obtain ⟨v,m⟩ := non
      by_cases yes : Rich C A e (S.erase v)
      · exact ⟨S,Subset.rfl,no,.inr ⟨_,yes,v,insert_erase m⟩⟩
      obtain ⟨T,sub,rest⟩ := ih _ (erase_ssubset m) yes
      exact ⟨T,sub.trans (erase_subset v S),rest⟩
    exact ⟨S,Subset.rfl,no,.inl (not_nonempty_iff_eq_empty.mp non)⟩

end Frequent

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
