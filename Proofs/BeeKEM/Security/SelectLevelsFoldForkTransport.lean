module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkDepth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

theorem transport {Y : Type} {B : Finset Y} {S : V → Bool → Y → Prop}
    (lift : ∀ x ∈ A, ∃ y ∈ B, ∀ v b, R v b x → S v b y)
    (yes : tree R 0 d A) : tree S 0 d B := by
  induction d generalizing A B with
  | zero =>
    rw [tree,card_pos] at yes ⊢
    obtain ⟨x,hx⟩ := yes
    obtain ⟨y,hy,_⟩ := lift x hx
    exact ⟨y,hy⟩
  | succ d ih =>
    rw [tree] at yes ⊢
    obtain ⟨v,split⟩ := yes
    refine ⟨v,fun b ↦ ih ?_ (split b)⟩
    intro x hx
    obtain ⟨ha,req⟩ := mem_child.mp hx
    obtain ⟨y,hy,yes⟩ := lift x ha
    exact ⟨y,mem_child.mpr ⟨hy,yes v b req⟩,yes⟩

theorem replicate (a : X) (mem : a ∈ A) (both : ∃ v, ∀ b, R v b a) (d : Nat) :
    tree R 0 d A := by
  obtain ⟨v,yes⟩ := both
  induction d generalizing A with
  | zero => rw [tree]; exact card_pos.mpr ⟨a,mem⟩
  | succ d ih =>
    rw [tree]
    exact ⟨v,fun b ↦ ih (mem_child.mpr ⟨mem,yes b⟩)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
