module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPaintMatrix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Coloring

variable {act : X → Prop} {l : Nat}

def edge (R : V → Bool → X → Prop) (x y : X) :=
  ∃ v, R v true x ∧ R v false y

def Can (R : V → Bool → X → Prop) (act : X → Prop) (l : Nat) :=
  ∃ tag : Subtype act → Fin l, ∀ x y, edge R x.val y.val → tag x ≠ tag y

theorem can_iff :
    Can R act l ↔ ∃ D : Fin l → V → Bool, ∀ x, act x → ∃ j, fits R (D j) x := by
  classical
  constructor
  · rintro ⟨tag,proper⟩
    let need := fun j v ↦ ∃ x, tag x = j ∧ R v true x.val
    let table := fun j v ↦ decide (need j v)
    refine ⟨table,fun x hx ↦ ⟨tag ⟨x,hx⟩,?_⟩⟩
    rintro v (_|_) h
    · apply decide_eq_false
      rintro ⟨y,eq,yes⟩
      exact proper y ⟨x,hx⟩ ⟨v,yes,h⟩ eq
    exact decide_eq_true ⟨⟨x,hx⟩,rfl,h⟩
  rintro ⟨D,ok⟩
  choose tag use using fun x : Subtype act ↦ ok x.val x.property
  refine ⟨tag,?_⟩
  rintro x y ⟨v,yes,no⟩ eq
  have left := use x v true yes
  rw [eq] at left
  exact Bool.noConfusion (left.symm.trans (use y v false no))

theorem Can.weaken {smaller : X → Prop} (ok : Can R act l)
    (sub : ∀ x, smaller x → act x) : Can R smaller l := by
  obtain ⟨D,valid⟩ := can_iff.mp ok
  exact can_iff.mpr ⟨D,fun x m ↦ valid x (sub x m)⟩

theorem none_iff : Can R act 0 ↔ ∀ x, ¬act x := by
  refine ⟨?_,fun no ↦ can_iff.mpr ⟨Fin.elim0,fun x m ↦ (no x m).elim⟩⟩
  rintro ⟨tag,_⟩ x h
  exact Fin.elim0 (tag ⟨x,h⟩)

end Coloring

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
