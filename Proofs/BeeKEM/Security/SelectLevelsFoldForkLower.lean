module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkUpper

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

theorem child_missed (v : V) (b : Bool) :
    missed R (child R A v b) (D.filter fun f ↦ f v = b) ⊆ missed R A D := by
  intro x h
  obtain ⟨hx,fail⟩ := mem_missed.mp h
  obtain ⟨mem,must⟩ := mem_child.mp hx
  refine mem_missed.mpr ⟨mem,?_⟩
  rintro ⟨f,hf,ok⟩
  exact fail ⟨f,mem_filter.mpr ⟨hf,ok v b must⟩,ok⟩

theorem lower (yes : tree R e d A) (few : (missed R A D).card ≤ e) : 2^d ≤ D.card := by
  classical
  induction d generalizing A D with
  | zero =>
    rw [tree] at yes
    rw [pow_zero]
    by_contra! h
    have empty : D = ∅ := card_eq_zero.mp (by omega)
    have sub : A ⊆ missed R A D := by
      intro x hx
      exact mem_missed.mpr ⟨hx,by simp [empty]⟩
    exact yes.not_ge ((card_le_card sub).trans few)
  | succ d ih =>
    rw [tree] at yes
    obtain ⟨v,good⟩ := yes
    have le (b : Bool) : 2^d ≤ (D.filter fun f ↦ f v = b).card :=
      ih (good b) ((card_le_card (child_missed v b)).trans few)
    rw [pow_succ,Nat.mul_two]
    refine (Nat.add_le_add (le true) (le false)).trans_eq ?_
    simpa only [Bool.not_eq_true] using
      (card_filter_add_card_filter_not (s := D) (fun f ↦ f v = true))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
