module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelSide

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

noncomputable def change (b : Bool) (T : Finset V) (v : V) : Bool := by
  classical
  exact if v ∈ T then !b else b

theorem forced (S : Finset V) (v : V) (b : Bool) (G : V → V → Prop) :
    ∃ D : Finset (V → Bool), D.card ≤ 2^(neighbors G S v b).card ∧
      ∀ x, consistent R x → respects R G x → R v b x → ∃ f ∈ D, matchesOn R S f x := by
  classical
  refine ⟨(neighbors G S v b).powerset.image (change b),
    card_image_le.trans_eq (card_powerset _),?_⟩
  intro x good adj given
  let B := S.filter fun w ↦ R w (!b) x
  have sub : B ⊆ neighbors G S v b := by
    intro w mem
    obtain ⟨mw,off⟩ := mem_filter.mp mem
    refine mem_neighbors.mpr ⟨mw,?_,opposite adj given off⟩
    rintro rfl
    exact different good given off
  refine ⟨change b B,mem_image_of_mem _ (mem_powerset.mpr sub),?_⟩
  intro w mem c need
  by_cases eq : c = b
  · subst c
    exact ite_eq_right (show w ∉ B from fun h ↦ different good need (mem_filter.mp h).2)
  have h := Bool.eq_not_of_ne eq
  subst c
  exact ite_eq_left (show w ∈ B from mem_filter.mpr ⟨mem,need⟩)

noncomputable def fallback (v : V) (b : Bool) (f : V → Bool) (w : V) : Bool := by
  classical
  exact if w = v then !b else f w

theorem rest [DecidableEq V] (skip : ¬ R v b x) (ok : matchesOn R (S.erase v) f x) :
    matchesOn R S (fallback v b f) x := by
  intro w mem c need
  unfold fallback
  split
  · next eq =>
    subst w
    exact (Bool.eq_not_of_ne (show c ≠ b from fun h ↦ skip (h ▸ need))).symm
  next ne => exact ok w (mem_erase.mpr ⟨ne,mem⟩) c need

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
