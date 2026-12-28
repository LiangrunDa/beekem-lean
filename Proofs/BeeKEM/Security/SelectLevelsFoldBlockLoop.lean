module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Components

open Relation (ReflTransGen)
variable {G : V → V → Prop} {u w : V} {f : V → Bool} {C : V → Finset (V → Bool)}
    {l : Nat}

theorem reach_mono {G' : V → V → Prop} (le : ∀ a b, G a b → G' a b)
    (path : ReflTransGen G v w) : ReflTransGen G' v w := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (le _ _ step)

variable [Fintype V]

theorem block_mono {G' : V → V → Prop} (le : ∀ a b, G a b → G' a b) (v : V) :
    block G v ⊆ block G' v := by
  intro w mem
  obtain ⟨fwd,back⟩ := mem_block.mp mem
  exact mem_block.mpr ⟨reach_mono le fwd,reach_mono le back⟩

def Compact (R : V → Bool → X → Prop) (A : Finset X) (e l : Nat) :=
  ∀ v, ¬ graph R A e v v ∧ 2^(block (graph R A e) v).card ≤ l

theorem Compact.relax {e' l' : Nat} (ok : Compact R A e l)
    (few : e ≤ e') (pay : l ≤ l') : Compact R A e' l' := by
  have le : ∀ a b, graph R A e' a b → graph R A e a b := fun _ _ h ↦ lt_of_le_of_lt few h
  exact fun v ↦ ⟨fun h ↦ (ok v).1 (le v v h),
    (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card (block_mono le v))).trans
      ((ok v).2.trans pay)⟩

theorem Compact.localize (ok : Compact R A e l) :
    Local R A ((Fintype.card V+1)*e) l := by
  classical
  let t := (Fintype.card V+1)*e
  have le : e ≤ t := by unfold t; rw [add_mul,one_mul]; exact Nat.le_add_left _ _
  intro v
  obtain ⟨D,cheap,works⟩ := solve_block (R := R) (graph R A t) v
  refine ⟨D,cheap.trans ((ok.relax le le_rfl v).2),?_⟩
  let B := fun w ↦ together R A w w
  have low (w : V) : (B w).card ≤ e := not_lt.mp (ok w).1
  have sub : missed (inside R (graph R A t) v) A D ⊆ univ.biUnion B := by
    intro x h
    obtain ⟨mem,no⟩ := mem_missed.mp h
    have bad : ¬ consistent R x := fun good ↦ no (works x good)
    unfold consistent at bad
    push Not at bad
    obtain ⟨w,on,off⟩ := bad
    exact mem_biUnion.mpr ⟨w,mem_univ _,together_iff.mpr ⟨mem,on,off⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul univ B e
    (fun w _ ↦ low w)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem Compact.zero : Compact R A 0 l ↔
    (∀ x ∈ A, consistent R x) ∧ ∀ v, 2^(block (graph R A 0) v).card ≤ l := by
  constructor
  · intro ok
    exact ⟨fun x hx v a b ↦ (ok v).1 (exact_graph.mpr ⟨x,hx,a,b⟩),fun v ↦ (ok v).2⟩
  rintro ⟨ok,le⟩ v
  refine ⟨?_,le v⟩
  intro h
  obtain ⟨x,hx,a,b⟩ := exact_graph.mp h
  exact ok x hx v a b

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
