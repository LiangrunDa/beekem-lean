module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelRank

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

def Through (G : V → V → Prop) (W : Finset V) :=
  ∃ r : V → Nat, ∀ v w, v ∉ W → w ∉ W → G v w → r v < r w

theorem Through.light {W : Finset V} (ok : Through G W) (S : Finset V) :
    Light G S (2^W.card) := by
  classical
  obtain ⟨r,lt⟩ := ok
  intro T _ non
  by_cases yes : (T \ W).Nonempty
  · obtain ⟨v,m,top⟩ := exists_max_image _ r yes
    obtain ⟨mem,out⟩ := mem_sdiff.mp m
    have sub : neighbors G T v true ⊆ W := by
      intro w hw
      obtain ⟨mw,_,edge⟩ := mem_neighbors.mp hw
      by_contra no
      exact (lt v w out no edge).not_ge (top w (mem_sdiff.mpr ⟨mw,no⟩))
    exact ⟨v,mem,true,Nat.pow_le_pow_right (by decide) (card_le_card sub)⟩
  have inc : T ⊆ W := fun w mw ↦ by_contra fun out ↦ yes ⟨w,mem_sdiff.mpr ⟨mw,out⟩⟩
  obtain ⟨v,mem⟩ := non
  have sub : neighbors G T v true ⊆ W := fun _ h ↦ inc (mem_neighbors.mp h).1
  exact ⟨v,mem,true,Nat.pow_le_pow_right (by decide) (card_le_card sub)⟩

theorem via_set [Fintype V] (W : Finset V) (ok : Through (graph R A e) W)
    (no : ∀ v, ¬ graph R A e v v) (cheap : 2^W.card ≤ l) : Thin R A e l :=
  (Thin.mono (e' := e) (show Thin R A e (2^W.card) from ⟨no,ok.light univ⟩) le_rfl cheap)

theorem through_iff (G : V → V → Prop) (W : Finset V) :
    Through G W ↔ Components.ordered (fun v w ↦ v ∉ W ∧ w ∉ W ∧ G v w) := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,fun v w ok ↦ h v w ok.1 ok.2.1 ok.2.2⟩
  rintro ⟨r,h⟩
  exact ⟨r,fun v w a b c ↦ h v w ⟨a,b,c⟩⟩

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
