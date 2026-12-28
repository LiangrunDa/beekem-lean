module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignJoin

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

theorem build (empty : ¬ live (fun _ ↦ False)) (up : Upward live)
    (stop : ¬ Fork (focus i) k R live d p) :
    ∃ (B : Word m q d → ArrayAt m q) (e : Word m q d → Event m),
      Small q k live p e ∧ Includes (focus i) k R p B e := by
  classical
  induction d generalizing p with
  | zero =>
    refine ⟨fun _ _ _ _ ↦ false,fun _ _ ↦ True,
      ⟨fun _ _ _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ all True,fun _ ↦ ?_⟩,
      fun _ _ _ ↦ ⟨fun _ ↦ none,trivial⟩⟩
    exact fun large ↦ stop (up (fun _ h ↦ h.1) large)
  | succ d ih =>
    obtain ⟨M,next⟩ := reduce stop
    let side := fun a ↦ child (focus i) k p a (opp M a)
    let weak := fun a ↦ ¬ Fork (focus i) k R live d (side a)
    have below (a : Axis m q) : ∃ (B : Word m q d → ArrayAt m q) (e : Word m q d → Event m),
        Small q k live (side a) e ∧ (weak a → Includes (focus i) k R (side a) B e) := by
      by_cases lo : weak a
      · obtain ⟨B,e,small,yes⟩ := ih lo
        exact ⟨B,e,small,fun _ ↦ yes⟩
      refine ⟨fun _ ↦ M,fun _ _ ↦ False,⟨fun _ _ _ h ↦ h.elim,fun _ ↦ all False,fun _ ↦ ?_⟩,
        fun h ↦ (lo h).elim⟩
      simpa only [and_false] using empty
    choose B e small follow using below
    let A : Word m q (d+1) → ArrayAt m q := fun w ↦ (w 0).elim M fun a ↦ B a (Fin.tail w)
    refine ⟨A,piece i M k weak e,merge empty up small,fun t hp miss ↦ ?_⟩
    have reach : ∃ a, test i M k weak a t := by
      rcases next t hp with good|⟨a,no,_,eq,h⟩
      · exact (miss ⟨fun _ ↦ none,good⟩).elim
      exact ⟨a,⟨no,eq⟩,h⟩
    obtain ⟨a,first⟩ := exists_first _ reach
    have rest : ¬∃ w, covers (focus i) k R (B a w) t := by
      rintro ⟨w,h⟩
      exact miss ⟨Fin.cons (some a) w,by
        simpa only [A,Fin.cons_zero,Option.elim_some,Fin.tail_cons] using h⟩
    obtain ⟨w,h⟩ := follow a first.1.1.1 t ⟨hp,first.1.1.2,first.1.2⟩ rest
    exact ⟨Fin.cons (some a) w,cons_piece w |>.mpr ⟨first,h⟩⟩

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
