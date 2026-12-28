module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

noncomputable def child (R : V → Bool → X → Prop) (A : Finset X) (v : V) (b : Bool) : Finset X := by
  classical
  exact A.filter (R v b)

theorem mem_child : x ∈ child R A v b ↔ x ∈ A ∧ R v b x := by
  classical
  simp only [child,mem_filter]

def tree (R : V → Bool → X → Prop) (e : Nat) : Nat → Finset X → Prop
  | 0, A => e < A.card
  | d+1, A => ∃ v, ∀ b, tree R e d (child R A v b)

def fits (R : V → Bool → X → Prop) (f : V → Bool) (x : X) :=
  ∀ v b, R v b x → f v = b

noncomputable def missed (R : V → Bool → X → Prop) (A : Finset X) (D : Finset (V → Bool)) :
    Finset X := by
  classical
  exact A.filter fun x ↦ ¬ ∃ f ∈ D, fits R f x

theorem mem_missed : x ∈ missed R A D ↔ x ∈ A ∧ ¬ ∃ f ∈ D, fits R f x := by
  classical
  simp only [missed,mem_filter]

theorem mono {A' : Finset X} {e' : Nat} (sub : A ⊆ A') (low : e' ≤ e)
    (yes : tree R e d A) : tree R e' d A' := by
  induction d generalizing A A' with
  | zero =>
    rw [tree] at yes ⊢
    exact lt_of_le_of_lt low (lt_of_lt_of_le yes (card_le_card sub))
  | succ d ih =>
    rw [tree] at yes ⊢
    obtain ⟨v,h⟩ := yes
    exact ⟨v,fun b ↦ ih (fun _ m ↦ mem_child.mpr ((mem_child.mp m).imp_left (@sub _))) (h b)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
