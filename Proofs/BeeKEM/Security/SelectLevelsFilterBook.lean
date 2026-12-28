module

public import Proofs.BeeKEM.Security.SelectLevelsFilterFits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

noncomputable def count (q L : Nat) := (Separator.list q L).card

noncomputable def book (q L : Nat) (a : Fin (count q L)) : Mask q :=
  ((Separator.list q L).equivFin.symm a).val

theorem in_book {M : Mask q} {L : Nat} (mem : M ∈ Separator.list q L) :
    ∃ a, book q L a = M := by
  exact ⟨(Separator.list q L).equivFin ⟨M,mem⟩,by simp [book]⟩

theorem count_poly {q L : Nat → Nat} (pq : PolyBound q) (pL : PolyBound L) :
    PolyBound (fun z ↦ count (q z) (L z)) := by
  let p := pq.add (PolyBound.const 1)
  obtain ⟨c,t,hi⟩ := (pL.mul ((p.add p).add (PolyBound.const 1))).mul (pq.add (PolyBound.const 2))
  exact ⟨c,t,fun z hz ↦ (Separator.size _ _).trans (hi z hz)⟩

variable {L : Nat} {i : Slot q} {t : Transcript (User m)}

def Light (L k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ price k i t ≤ L

def Heavy (L k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ L < price k i t

def First (k : Nat) (i : Slot q) (a : Fin (count q L)) (t : Transcript (User m)) :=
  Fits k i t (book q L a) ∧ ∀ b < a, ¬ Fits k i t (book q L b)

def Assigned (k : Nat) (i : Slot q) (a : Fin (count q L)) (t : Transcript (User m)) :=
  Light L k i t ∧ First k i a t

theorem First.unique {a b : Fin (count q L)} (ha : First k i a t) (hb : First k i b t) :
    a = b := le_antisymm (le_of_not_gt (fun h ↦ ha.2 b h hb.1))
      (le_of_not_gt (fun h ↦ hb.2 a h ha.1))

theorem allocate (log : Timing.Actual t.dag t.log) :
    Light L k i t ↔ ∃! a : Fin (count q L), Assigned k i a t := by
  classical
  constructor
  · intro yes
    obtain ⟨M,mem,fit⟩ := can log yes.1 yes.2
    obtain ⟨a,rfl⟩ := in_book mem
    let V := univ.filter (fun b : Fin (count q L) ↦ Fits k i t (book q L b))
    have nonempty : V.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,fit⟩⟩
    have first : First k i (V.min' nonempty) t :=
      ⟨(mem_filter.mp (V.min'_mem nonempty)).2,fun b low f ↦
        low.not_ge (V.min'_le b (mem_filter.mpr ⟨mem_univ _,f⟩))⟩
    exact ⟨_,⟨yes,first⟩,fun _ h ↦ h.2.unique first⟩
  rintro ⟨_,h,_⟩
  exact h.1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
