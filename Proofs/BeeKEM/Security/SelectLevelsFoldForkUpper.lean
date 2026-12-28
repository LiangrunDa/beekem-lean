module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

def width (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => n * width n d + 1

theorem width_pos (n d : Nat) : 0 < width n (d+1) := by
  rw [width]
  exact Nat.succ_pos _

theorem width_poly {N : Nat → Nat} (pn : PolyBound N) (d : Nat) :
    PolyBound (fun z ↦ width (N z) d) := by
  induction d with
  | zero => exact PolyBound.const 0
  | succ d ih => exact (pn.mul ih).add (PolyBound.const 1)

theorem upper [Fintype V] (no : ¬ tree R e d A) :
    ∃ D : Finset (V → Bool), D.card ≤ width (Fintype.card V) d ∧
      (missed R A D).card ≤ Fintype.card V ^ d * e := by
  classical
  induction d generalizing A with
  | zero =>
    rw [tree] at no
    refine ⟨∅,le_rfl,?_⟩
    rw [pow_zero,one_mul]
    exact (card_le_card (show missed R A ∅ ⊆ A from fun _ h ↦ (mem_missed.mp h).1)).trans
      (not_lt.mp no)
  | succ d ih =>
    rw [tree] at no
    push Not at no
    choose side stop using no
    choose D size few using fun v ↦ ih (stop v)
    let f := fun v ↦ !(side v)
    let C := insert f (univ.biUnion D)
    let rest := fun v ↦ missed R (child R A v (side v)) (D v)
    have sub : missed R A C ⊆ univ.biUnion rest := by
      intro x bad
      obtain ⟨mem,away⟩ := mem_missed.mp bad
      have fail : ¬ fits R f x := fun ok ↦ away ⟨f,mem_insert_self ..,ok⟩
      unfold fits at fail
      push Not at fail
      obtain ⟨v,b,must,neq⟩ := fail
      have eq : b = side v := by
        unfold f at neq
        cases h : side v <;> cases b <;> first | rfl | simp [h] at neq
      subst b
      refine mem_biUnion.mpr ⟨v,mem_univ _,mem_missed.mpr ⟨mem_child.mpr ⟨mem,must⟩,?_⟩⟩
      rintro ⟨g,hg,ok⟩
      exact away ⟨g,mem_insert_of_mem (mem_biUnion.mpr ⟨v,mem_univ _,hg⟩),ok⟩
    refine ⟨C,(card_insert_le ..).trans ?_,(card_le_card sub).trans ?_⟩
    · rw [width]
      exact Nat.add_le_add_right
        (card_biUnion_le_card_mul univ D _ (fun v _ ↦ size v)) _
    rw [pow_succ',mul_assoc]
    exact card_biUnion_le_card_mul univ rest _ (fun v _ ↦ few v)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
