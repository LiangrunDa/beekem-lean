module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichFill

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Frequent

variable [DecidableEq V] {C : X → Finset V} {S T U : Finset V} {l : Nat}

open Phase.Learning.BatchFit.Prune.Filtered

theorem cover [Fintype V] (R : V → Bool → X → Prop) (A : Finset X)
    (C : X → Finset V) (e : Nat) :
    ∃ D : Finset (V → Bool), D.card ≤ (many C A e).card ∧
      (missed R A D).card ≤ (errors R A C).card +
        ((many C A e).card * Fintype.card V + 1) * e := by
  classical
  obtain ⟨B,_,le,size⟩ := trim C A e
  obtain ⟨D,small,loss⟩ := lift R size
  exact ⟨D,small,loss.trans (Nat.add_le_add_left le _)⟩

theorem Limited.cover [Fintype V] (ok : Limited C A e d) (R : V → Bool → X → Prop) :
    ∃ D : Finset (V → Bool), D.card ≤ VCD.bound (Fintype.card V) d ∧
      (missed R A D).card ≤ (errors R A C).card + (Fintype.card V).choose (d+1) * e := by
  classical
  obtain ⟨B,_,le,size⟩ := ok.trim
  obtain ⟨D,small,loss⟩ := lift R size
  exact ⟨D,small,loss.trans (Nat.add_le_add_left le _)⟩

noncomputable def specified (R : V → Bool → X → Prop) (A : Finset X)
    (S U : Finset V) : Finset X := by
  classical
  exact A.filter fun x ↦ ∀ v ∈ S, R v (bit U v) x

def Forced (R : V → Bool → X → Prop) (A : Finset X) (e : Nat) (S : Finset V) :=
  ∀ U ⊆ S, e < (specified R A S U).card

theorem pattern (ok : Forced R A e S) (few : (missed R A D).card ≤ e)
    (sub : U ⊆ S) :
    ∃ f ∈ D, S.filter (fun v ↦ f v = true) = U := by
  classical
  have no : ¬ specified R A S U ⊆ missed R A D :=
    fun inc ↦ (ok U sub).not_ge ((card_le_card inc).trans few)
  obtain ⟨x,m,h⟩ := not_subset.mp no
  obtain ⟨mem,used⟩ := mem_filter.mp m
  have yes : ∃ f ∈ D, fits R f x := by
    by_contra bad
    exact h (mem_missed.mpr ⟨mem,bad⟩)
  obtain ⟨f,inside,fit⟩ := yes
  refine ⟨f,inside,?_⟩
  ext v
  rw [mem_filter]
  by_cases hv : v ∈ S
  · rw [fit v _ (used v hv),bit,decide_eq_true_eq,and_iff_right hv]
  simp [hv,mt (@sub v) hv]

theorem Forced.lower (ok : Forced R A e S) (few : (missed R A D).card ≤ e) :
    2^S.card ≤ D.card := by
  have sub : S.powerset ⊆ D.image (fun f ↦ S.filter fun v ↦ f v = true) := by
    intro U m
    exact mem_image.mpr (pattern ok few (mem_powerset.mp m))
  rw [← card_powerset]
  exact (card_le_card sub).trans card_image_le

end Frequent

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
