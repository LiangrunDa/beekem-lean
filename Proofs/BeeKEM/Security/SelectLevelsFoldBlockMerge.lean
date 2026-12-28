module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockLast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Components

open Relation (ReflTransGen)
variable {G : V → V → Prop} {u w : V} {f : V → Bool} {C : V → Finset (V → Bool)}
    {l : Nat}

noncomputable def exceptions (R : V → Bool → X → Prop) (A : Finset X) (G : V → V → Prop) :
    Finset X := by
  classical
  exact A.filter fun x ↦ ¬ agrees R G x

theorem exceptional : x ∈ exceptions R A G ↔ x ∈ A ∧ ¬ agrees R G x := by
  classical
  simp [exceptions]

theorem project (G : V → V → Prop) (v : V) :
    missed (inside R G v) A D ⊆ missed R A D := by
  intro x hx
  obtain ⟨mem,no⟩ := mem_missed.mp hx
  refine mem_missed.mpr ⟨mem,?_⟩
  rintro ⟨f,hf,ok⟩
  exact no ⟨f,hf,fun w b h ↦ ok w b h.2⟩

variable [Fintype V]

noncomputable def merge (G : V → V → Prop) (C : V → Finset (V → Bool)) : Finset (V → Bool) := by
  classical
  exact insert (fun _ ↦ false) (univ.biUnion fun v ↦ (C v).image (extend G v))

theorem size (G : V → V → Prop) (cheap : ∀ v, (C v).card ≤ l) :
    (merge G C).card ≤ Fintype.card V * l + 1 := by
  classical
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    (card_biUnion_le_card_mul univ _ l (fun v _ ↦ card_image_le.trans (cheap v))) _)

theorem combine (mem : x ∈ A) (ord : agrees R G x)
    (hit : ∀ v, x ∉ missed (inside R G v) A (C v)) :
    ∃ f ∈ merge G C, fits R f x := by
  classical
  by_cases yes : ∃ v, R v true x
  · obtain ⟨v,top⟩ := terminal G yes
    have ok : ∃ f ∈ C v, fits (inside R G v) f x :=
      by_contra fun no ↦ hit v (mem_missed.mpr ⟨mem,no⟩)
    obtain ⟨f,ha,fit⟩ := ok
    exact ⟨extend G v f,mem_insert_of_mem (mem_biUnion.mpr
      ⟨v,mem_univ _,mem_image_of_mem _ ha⟩),extend_fits ord top fit⟩
  refine ⟨_,mem_insert_self ..,?_⟩
  rintro v (_|_) h
  · rfl
  exact (yes ⟨v,h⟩).elim

theorem cost (low : ∀ v, (missed (inside R G v) A (C v)).card ≤ e) :
    (missed R A (merge G C)).card ≤ (exceptions R A G).card + Fintype.card V * e := by
  classical
  let B := fun v ↦ missed (inside R G v) A (C v)
  have sub : missed R A (merge G C) ⊆ exceptions R A G ∪ univ.biUnion B := by
    intro x bad
    obtain ⟨mem,no⟩ := mem_missed.mp bad
    apply mem_union.mpr
    by_cases ok : agrees R G x
    · right
      by_contra h
      exact no (combine mem ok (fun v hv ↦ h (mem_biUnion.mpr ⟨v,mem_univ _,hv⟩)))
    exact .inl (exceptional.mpr ⟨mem,ok⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul univ B _ (fun v _ ↦ low v)) _))

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
