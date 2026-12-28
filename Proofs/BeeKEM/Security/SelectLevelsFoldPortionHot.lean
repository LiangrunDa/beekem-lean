module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPortionChoose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

def Sparse (ok : X → V → Prop) (B : Finset X) (e : Nat) :=
  ∀ v, (block ok B v).card ≤ e

theorem Sparse.bound (low : Sparse ok B e) (sub : B ⊆ A) (D : Finset V) :
    B.card ≤ (missed ok A D).card + D.card * e := by
  classical
  have inc : B ⊆ missed ok A D ∪ D.biUnion (block ok B) := by
    intro x m
    by_cases yes : ∃ v ∈ D, ok x v
    · obtain ⟨v,hv,fits⟩ := yes
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_block.mpr ⟨m,fits⟩⟩)
    exact mem_union_left _ (mem_missed.mpr ⟨sub m,yes⟩)
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul D _ e (fun v _ ↦ low v)) _))

theorem Good.tail_le (h : Good ok A c) (D : Finset V) (e : Nat) :
    (tail c A e).card ≤ (missed ok A D).card + D.card * e :=
  Sparse.bound (h.small e) (fun _ m ↦ (mem_tail.mp m).1) D

noncomputable def hot [Fintype V] (c : X → Option V) (A : Finset X) (e : Nat) :
    Finset V := by
  classical
  exact univ.filter fun v ↦ e < (group c A v).card

variable [Fintype V]

theorem mem_hot : v ∈ hot c A e ↔ e < (group c A v).card := by
  classical
  simp only [hot,mem_filter,mem_univ,true_and]

theorem hot_size (c : X → Option V) (A : Finset X) (e : Nat) :
    (hot c A e).card * (e+1) ≤ A.card := by
  classical
  let D := hot c A e
  have apart : (D : Set V).PairwiseDisjoint (group c A) := by
    intro v _ w _ ne
    exact disjoint_left.mpr fun _ h k ↦
      ne (Option.some.inj ((mem_group.mp h).2.symm.trans (mem_group.mp k).2))
  have inc : D.biUnion (group c A) ⊆ A := by
    intro x hx
    obtain ⟨_,_,m⟩ := mem_biUnion.mp hx
    exact (mem_group.mp m).1
  have le := card_le_card inc
  rw [card_biUnion apart] at le
  have step : (∑ _v ∈ D, (e+1)) ≤ ∑ v ∈ D, (group c A v).card :=
    sum_le_sum fun _ m ↦ mem_hot.mp m
  rw [sum_const,smul_eq_mul] at step
  exact step.trans le

theorem Good.hot_cover (h : Good ok A c) (e : Nat) :
    missed ok A (hot c A e) ⊆ tail c A e := by
  intro x m
  obtain ⟨mem,no⟩ := mem_missed.mp m
  exact mem_tail.mpr ⟨mem,fun v eq ↦ le_of_not_gt fun big ↦ no
    ⟨v,mem_hot.mpr big,h.sound x mem v eq⟩⟩

theorem Good.sandwich (h : Good ok A c) (e : Nat) :
    (missed ok A (hot c A e)).card ≤ (tail c A e).card ∧
      ∀ D, (tail c A e).card ≤ (missed ok A D).card + D.card * e :=
  ⟨card_le_card (h.hot_cover e),fun D ↦ h.tail_le D e⟩

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
