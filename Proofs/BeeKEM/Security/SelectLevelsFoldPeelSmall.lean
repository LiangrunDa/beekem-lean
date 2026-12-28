module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

theorem neighbors_mono (sub : T ⊆ S) (v : V) (b : Bool) :
    neighbors G T v b ⊆ neighbors G S v b := by
  intro w h
  obtain ⟨m,ne,edge⟩ := mem_neighbors.mp h
  exact mem_neighbors.mpr ⟨sub m,ne,edge⟩

theorem Light.of_degrees (low : ∀ v ∈ S, ∃ b, 2^(neighbors G S v b).card ≤ l) :
    Light G S l := by
  rintro T sub ⟨v,mem⟩
  obtain ⟨b,le⟩ := low v (sub mem)
  exact ⟨v,mem,b,(Nat.pow_le_pow_right (by decide : 0 < 2)
    (card_le_card (neighbors_mono sub v b))).trans le⟩

variable [Fintype V]

theorem Light.of_blocks (bound : ∀ v, 2^(Components.block G v).card ≤ l) :
    Light G univ l := by
  intro T _ yes
  let P := fun v (_ : Bool) (_ : Unit) ↦ v ∈ T
  obtain ⟨v,mem,top⟩ := Components.terminal (R := P) (x := ()) G yes
  refine ⟨v,mem,true,(Nat.pow_le_pow_right (by decide : 0 < 2)
    (card_le_card ?_)).trans (bound v)⟩
  intro w h
  obtain ⟨m,_,edge⟩ := mem_neighbors.mp h
  exact Components.mem_block.mpr ⟨.single edge,top w m (.single edge)⟩

theorem of_compact (ok : Components.Compact R A e l) : Thin R A e l :=
  ⟨fun v ↦ (ok v).1,Light.of_blocks (fun v ↦ (ok v).2)⟩

theorem Thin.mono {e' l' : Nat} (ok : Thin R A e l) (few : e ≤ e') (pay : l ≤ l') :
    Thin R A e' l' := by
  have le : ∀ v w, graph R A e' v w → graph R A e v w := fun _ _ h ↦ lt_of_le_of_lt few h
  refine ⟨fun v h ↦ ok.1 v (le v v h),fun T sub yes ↦ ?_⟩
  obtain ⟨v,mem,b,small⟩ := ok.2.mono le T sub yes
  exact ⟨v,mem,b,small.trans pay⟩

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
