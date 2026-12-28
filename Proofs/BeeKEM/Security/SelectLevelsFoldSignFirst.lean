module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignBox

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

namespace Cells

variable {r s : Event m} {f : Axis m q → Prop}

section First
variable {I : Type} [Fintype I]

def First (e : I → Event m) (i : I) (t : Transcript (User m)) :=
  e i t ∧ ∀ j, ¬ (Fintype.equivFin I j < Fintype.equivFin I i ∧ e j t)

theorem exists_first (e : I → Event m) (yes : ∃ i, e i t) : ∃ i, First e i t := by
  classical
  obtain ⟨i,p⟩ := yes
  let G := univ.filter fun j ↦ e j t
  obtain ⟨a,mem,low⟩ := exists_min_image G (Fintype.equivFin I)
    ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  exact ⟨a,(mem_filter.mp mem).2,fun j h ↦
    h.1.not_ge (low j (mem_filter.mpr ⟨mem_univ _,h.2⟩))⟩

theorem unique_first {e : I → Event m} {i j : I} (l : First e i t) (r : First e j t) : i = j := by
  apply (Fintype.equivFin I).injective
  exact le_antisymm (not_lt.mp fun h ↦ l.2 _ ⟨h,r.1⟩) (not_lt.mp fun h ↦ r.2 _ ⟨h,l.1⟩)

end First

def opp (M : ArrayAt m q) (a : Axis m q) := !(M a.1 a.2.1 a.2.2)

def test (i : Slot q) (M : ArrayAt m q) (k : Nat) (f : Axis m q → Prop)
    (a : Axis m q) : Event m :=
  fun t ↦ (f a ∧ i = a.1) ∧ literal k a t (opp M a)

theorem first_box (i : Slot q) (M : ArrayAt m q) (k : Nat) (f : Axis m q → Prop) (a : Axis m q) :
    Box q k (First (test i M k f) a) := by
  unfold First test
  refine (offered _ _ _).and (every _ ?_)
  intro j
  simpa only [and_assoc] using blocked (k := k)
    (Fintype.equivFin _ j < Fintype.equivFin _ a ∧ (f j ∧ i = j.1)) j (opp M j)

def Unique {I : Type} (e : I → Event m) : Prop := ∀ t i j, e i t → e j t → i = j

structure Small (q k : Nat) (live : Event m → Prop) (p : Event m)
    {I : Type} (e : I → Event m) : Prop where
  unique : Unique e
  box : ∀ j, Box q k (e j)
  low : ∀ j, ¬ live (fun t ↦ p t ∧ e j t)

def Includes (g : Request m q) (k R : Nat) (p : Event m)
    (B : Word m q d → ArrayAt m q) (e : Word m q d → Event m) : Prop :=
  ∀ t, p t → (¬ ∃ w, covers g k R (B w) t) → ∃ w, e w t

def Upward (live : Event m → Prop) : Prop :=
  ∀ ⦃p r : Event m⦄, (∀ t, p t → r t) → live p → live r

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
