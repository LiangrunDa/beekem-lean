module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleRestore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Learning

open Prefix (Word word)

variable {B : Nat} {r : Transcript (User m)} {Ω : Type}

variable (v : Bool → Ω → Transcript (User m)) (x : Fin N → Ω)
    (D : Directory m q B L)

def bank (refs : Cell q B L → Option (Fin N)) : Bank m q B L :=
  fun c ↦ (refs c).map fun l ↦ observe v (x l)

def Copies (G : Fin B → Prefix.Patch m q) : Prop :=
  (∀ w, (G w).initial = (D.val w).initial) ∧
  ∀ w j p, p ∈ (G w).words j ↔ p ∈ (D.val w).words j ∧ sampled v x j p

theorem encode :
    ∃ a : Note m q B L, ∃ refs : Cell q B L → Option (Fin N),
      Copies v x D (restore a (bank v x refs)) := by
  have each (c : Cell q B L) := choose_entry v x ((D.val c.1).words c.2.1)[c.2.2.val]?
  choose side refs eq using each
  let a : Note m q B L := (fun w ↦ (D.val w).initial,side)
  refine ⟨a,refs,fun w ↦ rfl,?_⟩
  intro w j p
  have step (l : Fin L) :
      ((bank v x refs (w,j,l)).map fun z ↦ z (a.2 (w,j,l)) j) = some p ↔
      ((D.val w).words j)[l.val]? = some p ∧ sampled v x j p := by
    rw [bank,Option.map_map]
    exact eq (w,j,l) p
  rw [mem_restore]
  simp only [step]
  constructor
  · rintro ⟨l,yes,on⟩
    exact ⟨List.mem_of_getElem? yes,on⟩
  rintro ⟨yes,on⟩
  obtain ⟨l,h⟩ := List.mem_iff_getElem?.mp yes
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨⟨l,lt.trans_le ((D.property w).size j)⟩,h,on⟩

theorem reconstruct :
    ∃ a : Note m q B L, ∃ refs : Cell q B L → Option (Fin N),
      Copies v x D (decode a (bank v x refs)).val := by
  obtain ⟨a,refs,ok⟩ := encode v x D
  have valid (w) : (restore a (bank v x refs) w).Small L := by
    refine ⟨restore_le _ _ _,fun j p yes ↦ ?_⟩
    exact (D.property w).valid _ _ ((ok.2 w j p).mp yes).1
  exact ⟨a,refs,by rw [decode_eq a _ valid]; exact ok⟩

end Learning

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
