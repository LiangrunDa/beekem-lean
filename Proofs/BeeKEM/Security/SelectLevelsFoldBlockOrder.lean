module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Components

open Relation (ReflTransGen)
variable {G : V → V → Prop} {u w : V} {f : V → Bool} {C : V → Finset (V → Bool)}
    {l : Nat}

def ordered (G : V → V → Prop) :=
  ∃ r : V → Nat, ∀ v w, G v w → r v < r w

theorem monotone {r : V → Nat} (ok : ∀ v w, G v w → r v < r w)
    (path : ReflTransGen G v w) : r v ≤ r w := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih => exact ih.trans (ok _ _ step).le

variable [Fintype V]

theorem ordered_iff : ordered G ↔ ∀ v w, G v w → ¬ ReflTransGen G w v := by
  constructor
  · rintro ⟨r,ok⟩ v w edge path
    exact (ok v w edge).not_ge (monotone ok path)
  intro no
  classical
  let F := fun v ↦ univ.filter fun u ↦ ReflTransGen G u v
  refine ⟨fun v ↦ (F v).card,fun v w h ↦ card_lt_card ⟨?_,?_⟩⟩
  · intro x m
    exact mem_filter.mpr ⟨mem_univ _,.tail (mem_filter.mp m).2 h⟩
  intro back
  exact no v w h (mem_filter.mp (back (show w ∈ F w from
    mem_filter.mpr ⟨mem_univ _,.refl⟩))).2

theorem ordered_small (ok : ordered G) (v : V) : (block G v).card ≤ 1 := by
  classical
  have sub : block G v ⊆ {v} := by
    intro w mem
    obtain ⟨a,b⟩ := mem_block.mp mem
    rcases a.cases_head with eq|⟨u,h,path⟩
    · exact mem_singleton.mpr eq.symm
    exact (ordered_iff.mp ok v u h (path.trans b)).elim
  exact (card_le_card sub).trans_eq (card_singleton _)

theorem two : Compact R A e 2 ↔ ordered (graph R A e) := by
  classical
  rw [ordered_iff]
  constructor
  · intro ok v w edge back
    have ne : v ≠ w := by rintro rfl; exact (ok v).1 edge
    have sub : ({v,w} : Finset V) ⊆ block (graph R A e) v :=
      insert_subset (mem_block.mpr ⟨.refl,.refl⟩) (singleton_subset_iff.mpr
        (mem_block.mpr ⟨.single edge,back⟩))
    have bound := (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card sub)).trans (ok v).2
    rw [card_pair ne] at bound
    contradiction
  intro no v
  exact ⟨fun h ↦ no v v h .refl,(Nat.pow_le_pow_right (by decide : 0 < 2)
    (ordered_small (ordered_iff.mpr no) v)).trans_eq (pow_one _)⟩

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
