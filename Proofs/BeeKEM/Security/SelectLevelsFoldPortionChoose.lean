module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPortionGroup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

noncomputable def takeFirst (ok : X → V → Prop) (v : V) (c : X → Option V) :
    X → Option V := by
  classical
  exact fun x ↦ if ok x v then some v else c x

theorem first_block (ok : X → V → Prop) (A : Finset X) (v : V) (c : X → Option V) :
    block ok A v ⊆ group (takeFirst ok v c) A v := by
  classical
  intro x h
  obtain ⟨m,yes⟩ := mem_block.mp h
  exact mem_group.mpr ⟨m,by simp [takeFirst,yes]⟩

theorem later [DecidableEq X] (ok : X → V → Prop) (A : Finset X) (v w : V)
    (c : X → Option V) : group c (A \ block ok A v) w ⊆ group (takeFirst ok v c) A w := by
  classical
  intro x h
  obtain ⟨m,eq⟩ := mem_group.mp h
  obtain ⟨mem,out⟩ := mem_sdiff.mp m
  have no : ¬ok x v := fun yes ↦ out (mem_block.mpr ⟨mem,yes⟩)
  exact mem_group.mpr ⟨mem,by simp [takeFirst,no,eq]⟩

theorem step_tail [DecidableEq X] (big : e < (block ok A v).card) (c : X → Option V) :
    tail (takeFirst ok v c) A e ⊆ tail c (A \ block ok A v) e := by
  classical
  intro x h
  obtain ⟨m,le⟩ := mem_tail.mp h
  have no : ¬ok x v := by
    intro yes
    exact big.not_ge ((card_le_card (first_block ok A v c)).trans
      (le v (by simp [takeFirst,yes])))
  refine mem_tail.mpr ⟨mem_sdiff.mpr ⟨m,fun on ↦ no (mem_block.mp on).2⟩,?_⟩
  intro w eq
  exact (card_le_card (later ok A v w c)).trans (le w (by simp [takeFirst,no,eq]))

theorem extend [DecidableEq X] (prev : Good ok (A \ block ok A v) c)
    (top : ∀ w, (block ok A w).card ≤ (block ok A v).card) :
    Good ok A (takeFirst ok v c) := by
  classical
  constructor
  · intro x m w eq
    by_cases yes : ok x v
    · have same : v = w := by simpa [takeFirst,yes] using eq
      exact same ▸ yes
    exact prev.sound x (mem_sdiff.mpr ⟨m,fun h ↦ yes (mem_block.mp h).2⟩)
      w (by simpa [takeFirst,yes] using eq)
  · intro x y iff
    simp only [takeFirst,iff v,prev.same x y iff]
  intro e w
  by_cases big : e < (block ok A v).card
  · refine (card_le_card ?_).trans (prev.small e w)
    intro x h
    obtain ⟨m,yes⟩ := mem_block.mp h
    exact mem_block.mpr ⟨step_tail big c m,yes⟩
  refine (card_le_card ?_).trans ((top w).trans (not_lt.mp big))
  intro x h
  obtain ⟨m,yes⟩ := mem_block.mp h
  exact mem_block.mpr ⟨(mem_tail.mp m).1,yes⟩

theorem exists_good [Fintype V] (ok : X → V → Prop) (A : Finset X) :
    ∃ c, Good ok A c := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases available : ∃ v, (block ok A v).Nonempty
    · obtain ⟨v,m⟩ := available
      obtain ⟨w,_,best⟩ := exists_max_image univ (fun w ↦ (block ok A w).card)
        ⟨v,mem_univ _⟩
      have non := card_pos.mp ((card_pos.mpr m).trans_le (best v (mem_univ _)))
      have sub : block ok A w ⊆ A := fun _ h ↦ (mem_block.mp h).1
      obtain ⟨c,good⟩ := ih _ (sdiff_ssubset sub non)
      exact ⟨_,extend good fun w ↦ best w (mem_univ _)⟩
    refine ⟨fun _ ↦ none,fun _ _ _ h ↦ by contradiction,fun _ _ _ ↦ rfl,?_⟩
    intro e v
    have empty : block ok (tail (fun _ ↦ (none : Option V)) A e) v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      obtain ⟨m,yes⟩ := mem_block.mp h
      exact available ⟨v,x,mem_block.mpr ⟨(mem_tail.mp m).1,yes⟩⟩
    simp [empty]

noncomputable def labels [Fintype V] (ok : X → V → Prop) (A : Finset X) :=
  (exists_good ok A).choose

theorem good [Fintype V] (ok : X → V → Prop) (A : Finset X) :
    Good ok A (labels ok A) := (exists_good ok A).choose_spec

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
