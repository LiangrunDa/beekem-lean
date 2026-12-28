module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichLimit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Frequent

variable [DecidableEq V] {C : X → Finset V} {S T U : Finset V} {l : Nat}

def bit (S : Finset V) (v : V) := decide (v ∈ S)

noncomputable def errors (R : V → Bool → X → Prop) (A : Finset X) (C : X → Finset V) :
    Finset X := by
  classical
  exact A.filter fun x ↦ ¬ fits R (bit (C x)) x

theorem mem_errors : x ∈ errors R A C ↔ x ∈ A ∧ ¬ fits R (bit (C x)) x := by
  classical
  simp only [errors,mem_filter]

theorem lift [DecidableEq X] {B : Finset X} (R : V → Bool → X → Prop)
    (size : ((A \ B).image C).card ≤ l) :
    ∃ D : Finset (V → Bool), D.card ≤ l ∧
      (missed R A D).card ≤ (errors R A C).card + B.card := by
  classical
  refine ⟨((A \ B).image C).image bit,card_image_le.trans size,
    (card_le_card ?_).trans (card_union_le _ _)⟩
  intro x h
  obtain ⟨m,no⟩ := mem_missed.mp h
  rw [mem_union]
  exact or_iff_not_imp_right.mpr fun out ↦ mem_errors.mpr ⟨m,fun fit ↦
    no ⟨_,mem_image_of_mem _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨m,out⟩)),fit⟩⟩

variable [Fintype V] {f : V → Bool}

noncomputable def fill (R : V → Bool → X → Prop) (f : V → Bool) (x : X) : Finset V := by
  classical
  exact univ.filter fun v ↦ if f v then ¬ R v false x else R v true x

omit [DecidableEq V] in
theorem mem_fill :
    v ∈ fill R f x ↔ if f v then ¬ R v false x else R v true x := by
  classical
  simp only [fill,mem_filter,mem_univ,true_and]

theorem fits_fill :
    fits R (bit (fill R f x)) x ↔ ∀ v, R v true x → ¬R v false x := by
  constructor
  · intro ok v yes no
    exact Bool.noConfusion ((ok v true yes).symm.trans (ok v false no))
  rintro ok v (_|_) h
  · apply decide_eq_false
    rw [mem_fill]
    split
    · exact not_not.mpr h
    exact fun yes ↦ ok v yes h
  apply decide_eq_true
  rw [mem_fill]
  split
  · exact ok v h
  exact h

theorem collision :
    x ∈ errors R A (fill R f) ↔ x ∈ A ∧ ∃ v, R v true x ∧ R v false x := by
  simp only [mem_errors,fits_fill,not_forall,not_not,exists_prop]

end Frequent

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
