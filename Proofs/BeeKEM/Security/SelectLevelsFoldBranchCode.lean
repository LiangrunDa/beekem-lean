module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchStep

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

abbrev Word (m q d : Nat) := Fin d → Option (Axis m q)
abbrev ListAt (m q d : Nat) := Word m q d → ArrayAt m q × Event m

def length (m q d : Nat) := Fintype.card (Word m q d)

theorem length_eq (m q d : Nat) :
    length m q d = ((q+1)*((m+1)*(q+1))+1)^d := by
  simp only [length,Word,Axis,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
    Slot,User,Fintype.card_fin]

def Works (g : Request m q) (k R : Nat) (live : Event m → Prop) (p : Event m)
    (D : ListAt m q d) :=
  (∀ w, ¬ live (D w).2) ∧
    ∀ t, p t → ∃ w, covers g k R (D w).1 t ∨ (D w).2 t

theorem compile (empty : ¬ live (fun _ ↦ False)) (stop : ¬ Fork g k R live d p) :
    ∃ D : ListAt m q d, Works g k R live p D := by
  classical
  induction d generalizing p with
  | zero =>
    exact ⟨fun _ ↦ (fun _ _ _ ↦ false,p),fun _ ↦ stop,fun _ h ↦ ⟨fun _ ↦ none,Or.inr h⟩⟩
  | succ d ih =>
    obtain ⟨M,step⟩ := reduce stop
    let side (a : Axis m q) := child g k p a (!(M a.1 a.2.1 a.2.2))
    let base : ArrayAt m q × Event m := (M,fun _ ↦ False)
    have below (a : Axis m q) : ∃ D : ListAt m q d,
        (∀ w, ¬ live (D w).2) ∧ (¬ Fork g k R live d (side a) →
          ∀ t, side a t → ∃ w, covers g k R (D w).1 t ∨ (D w).2 t) := by
      by_cases h : Fork g k R live d (side a)
      · exact ⟨fun _ ↦ base,fun _ ↦ empty,fun no ↦ (no h).elim⟩
      obtain ⟨D,few,yes⟩ := ih h
      exact ⟨D,few,fun _ ↦ yes⟩
    choose D few yes using below
    let book : ListAt m q (d+1) :=
      fun w ↦ (w 0).elim base fun a ↦ D a (Fin.tail w)
    refine ⟨book,fun w ↦ ?_,fun t hp ↦ ?_⟩
    · unfold book
      cases w 0 with
      | none => exact empty
      | some a => exact few a _
    rcases step t hp with good|⟨a,no,h⟩
    · exact ⟨fun _ ↦ none,.inl good⟩
    obtain ⟨w,found⟩ := yes a no t h
    refine ⟨Fin.cons (some a) w,?_⟩
    simpa only [book,Fin.cons_zero,Option.elim_some,Fin.tail_cons] using found

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
