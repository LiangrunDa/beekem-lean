module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleNotes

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

abbrev Bank (m q B L : Nat) := Cell q B L → Option (Record m q)

def restore (a : Note m q B L) (y : Bank m q B L) (w : Fin B) : Prefix.Patch m q where
  initial := a.1 w
  words j := (List.finRange L).filterMap fun l ↦
    (y (w,j,l)).map fun z ↦ z (a.2 (w,j,l)) j

variable (a : Note m q B L) (y : Bank m q B L) (w : Fin B)

theorem mem_restore (j : Slot q) (v : Word m (j.val+1)) :
    v ∈ (restore a y w).words j ↔
    ∃ l, ((y (w,j,l)).map fun z ↦ z (a.2 (w,j,l)) j) = some v := by
  simp only [restore,List.mem_filterMap,List.mem_finRange,true_and]

theorem restore_le (j : Slot q) : ((restore a y w).words j).length ≤ L :=
  (List.length_filterMap_le ..).trans List.length_finRange.le

noncomputable def decode : Directory m q B L := by
  classical
  exact if ok : ∀ u, (restore a y u).Small L then ⟨restore a y,ok⟩ else empty m q B L

theorem decode_eq (ok : ∀ u, (restore a y u).Small L) :
    (decode a y).val = restore a y := by
  classical
  simp only [decode,dite_eq_left ok]

variable (v : Bool → Ω → Transcript (User m)) (x : Fin N → Ω)
    (u : Option (Word m (j.val+1)))

def sampled (j : Slot q) (p : Word m (j.val+1)) : Prop :=
  ∃ l b, word (j.val+1) (v b (x l)) = p

theorem choose_entry :
    ∃ b : Bool, ∃ pos : Option (Fin N), ∀ p,
      (pos.map fun l ↦ word (j.val+1) (v b (x l))) = some p ↔
        u = some p ∧ sampled v x j p := by
  cases u with
  | none => exact ⟨false,none,fun _ ↦ by simp⟩
  | some z =>
    by_cases yes : sampled v x j z
    · obtain ⟨l,b,eq⟩ := yes
      refine ⟨b,some l,?_⟩
      intro p
      simp only [Option.map_some,eq,Option.some.injEq]
      exact ⟨fun h ↦ ⟨h,l,b,eq.trans h⟩,And.left⟩
    exact ⟨false,none,fun p ↦ ⟨(fun h ↦ nomatch h),fun h ↦
      (yes ((Option.some.inj h.1).symm ▸ h.2)).elim⟩⟩

end Learning

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
