module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocalTrail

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

namespace Local

def Remaining (k R : Nat) (i : Slot q) (p : Event m) (A : Finset (Table m q))
    (e : Trail m q d → Event m) :=
  ∀ t, p t → (¬ ∃ B ∈ A, (defects B k i t).card ≤ R) → ∃ w, e w t

theorem build (empty : ¬ live (fun _ ↦ False)) (up : Upward live)
    (stop : ¬ Fork (focus i) k R live d p) :
    ∃ (A : Finset (Table m q)) (e : Trail m q d → Event m),
      A.card ≤ nodes m q d ∧ Small q k live p e ∧ Remaining k R i p A e := by
  classical
  induction d generalizing p with
  | zero =>
    refine ⟨∅,fun _ _ ↦ True,le_rfl,
      ⟨fun _ _ _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ all True,fun _ ↦ ?_⟩,
      fun _ _ _ ↦ ⟨fun _ ↦ (0,0),trivial⟩⟩
    exact fun large ↦ stop (up (fun _ h ↦ h.1) large)
  | succ d ih =>
    obtain ⟨M,next⟩ := reduce stop
    let side := fun a ↦ child (focus i) k p a (opp M a)
    let weak := fun a ↦ ¬ Fork (focus i) k R live d (side a)
    have below (a : Coord m q) : ∃ (A : Finset (Table m q)) (e : Trail m q d → Event m),
        A.card ≤ nodes m q d ∧ Small q k live (side (i,a)) e ∧
        (weak (i,a) → Remaining k R i (side (i,a)) A e) := by
      by_cases lo : weak (i,a)
      · obtain ⟨A,e,le,small,yes⟩ := ih lo
        exact ⟨A,e,le,small,fun _ ↦ yes⟩
      refine ⟨∅,fun _ _ ↦ False,Nat.zero_le _,⟨fun _ _ _ h ↦ h.elim,fun _ ↦ all False,fun _ ↦ ?_⟩,
        fun h ↦ (lo h).elim⟩
      simpa only [and_false] using empty
    choose A e le small follow using below
    refine ⟨insert (M i) (univ.biUnion A),piece i M k weak e,size A _ le,merge up small,?_⟩
    intro t hp miss
    have reach : ∃ a, test i M k weak a t := by
      rcases next t hp with good|⟨a,no,_,eq,h⟩
      · exact (miss ⟨M i,mem_insert_self ..,good i rfl⟩).elim
      exact ⟨a,⟨no,eq⟩,h⟩
    obtain ⟨⟨j,a⟩,first⟩ := exists_first _ reach
    have eq : i = j := first.1.1.2
    subst j
    have rest : ¬∃ B ∈ A a, (defects B k i t).card ≤ R := by
      rintro ⟨B,mem,few⟩
      exact miss ⟨B,mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,mem⟩),few⟩
    obtain ⟨w,h⟩ := follow a first.1.1.1 t ⟨hp,rfl,first.1.2⟩ rest
    exact ⟨Fin.cons a w,by simpa only [piece,Fin.cons_zero,Fin.tail_cons] using And.intro first h⟩

end Local

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
