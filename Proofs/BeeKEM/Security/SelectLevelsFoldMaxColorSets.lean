module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Coloring

variable {X V J : Type} {l : Nat} {R : V → Bool → X × J → Prop}
    {active : X × J → Prop} {D : Fin l → V → Bool} {A B : Finset X} {x : X}

def retains (R : V → Bool → X × J → Prop) (active : X × J → Prop)
    (l : Nat) (A : Finset X) :=
  Can R (fun y ↦ y.1 ∈ A ∧ active y) l

def satisfied (R : V → Bool → X × J → Prop) (active : X × J → Prop)
    (D : Fin l → V → Bool) (x : X) :=
  ∀ j, active (x,j) → ∃ b, fits R (D b) (x,j)

theorem retains_iff :
    retains R active l A ↔ ∃ D : Fin l → V → Bool, ∀ x ∈ A, satisfied R active D x := by
  rw [retains,can_iff]
  constructor
  · rintro ⟨D,ok⟩
    exact ⟨D,fun x m j h ↦ ok (x,j) ⟨m,h⟩⟩
  rintro ⟨D,ok⟩
  refine ⟨D,?_⟩
  rintro ⟨x,j⟩ ⟨m,h⟩
  exact ok x m j h

theorem retains.mono (h : retains R active l A) (sub : B ⊆ A) :
    retains R active l B :=
  Can.weaken h (fun _ hx ↦ ⟨sub hx.1,hx.2⟩)

def Maximal (R : V → Bool → X × J → Prop) (active : X × J → Prop)
    (l : Nat) (A : Finset X) :=
  retains R active l A ∧ ∀ B, A ⊆ B → retains R active l B → B ⊆ A

def Largest (R : V → Bool → X × J → Prop) (active : X × J → Prop)
    (l : Nat) (A : Finset X) :=
  retains R active l A ∧ ∀ B, retains R active l B → B.card ≤ A.card

theorem Largest.maximal (h : Largest R active l A) : Maximal R active l A := by
  refine ⟨h.1,fun B sub ok ↦ ?_⟩
  rw [eq_of_subset_of_card_le sub (h.2 B ok)]

theorem maximal_iff [DecidableEq X] : Maximal R active l A ↔
    retains R active l A ∧ ∀ x ∉ A, ¬retains R active l (insert x A) := by
  constructor
  · rintro ⟨ok,big⟩
    exact ⟨ok,fun x m h ↦ m (big _ (subset_insert x A) h (mem_insert_self _ _))⟩
  rintro ⟨ok,no⟩
  exact ⟨ok,fun B sub h x m ↦ by_contra fun out ↦ no x out (h.mono (insert_subset m sub))⟩

theorem Maximal.exact (h : Maximal R active l A)
    (keep : ∀ x ∈ A, satisfied R active D x) :
    ∀ x, x ∈ A ↔ satisfied R active D x := by
  classical
  refine fun x ↦ ⟨keep x,fun hx ↦ ?_⟩
  apply h.2 (insert x A) (subset_insert ..) _ (mem_insert_self ..)
  refine retains_iff.mpr ⟨D,?_⟩
  intro y mem
  rcases mem_insert.mp mem with rfl|old
  · exact hx
  exact keep y old

theorem Maximal.realize (h : Maximal R active l A) :
    ∃ D : Fin l → V → Bool, ∀ x, x ∈ A ↔ satisfied R active D x := by
  obtain ⟨D,keep⟩ := retains_iff.mp h.1
  exact ⟨D,h.exact keep⟩

theorem largest_exists [Fintype X] (R : V → Bool → X × J → Prop)
    (active : X × J → Prop) (l : Nat) :
    ∃ A, Largest R active l A := by
  classical
  let good := univ.filter (retains R active l)
  have ne : good.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,retains_iff.mpr
      ⟨fun _ _ ↦ false,fun _ m ↦ (notMem_empty _ m).elim⟩⟩⟩
  obtain ⟨A,m,le⟩ := exists_max_image good Finset.card ne
  exact ⟨A,(mem_filter.mp m).2,fun B ok ↦ le B (mem_filter.mpr ⟨mem_univ _,ok⟩)⟩

end Coloring

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
