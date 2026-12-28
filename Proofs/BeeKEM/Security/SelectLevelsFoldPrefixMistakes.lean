module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixPatch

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

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

variable {C : Policy m q} {X : Transcript (User m) → Prop}

def Wrong (hh : 0 < h) (k : Nat) (i : Slot q) (C : Policy m q)
    (j : Slot q) (t : Transcript (User m)) : Prop :=
  (j ∈ Cuts.old hh i t ∧ C.rows t j = false) ∨ (j ∈ Cuts.held k i t ∧ C.rows t j = true)

def mistakes (hh : 0 < h) (k : Nat) (i : Slot q) (C : Policy m q)
    (X : Transcript (User m) → Prop) (j : Slot q) : Set (Word m (j.val+1)) :=
  {v | ∃ t, X t ∧ Wrong hh k i C j t ∧ word (j.val+1) t = v}

def Thin (hh : 0 < h) (k : Nat) (i : Slot q) (C : Policy m q)
    (X : Transcript (User m) → Prop) (L : Nat) : Prop :=
  ∀ j, (mistakes hh k i C X j).encard ≤ L

theorem needed {D : Patch m q} (ok : Correct hh k i (D.apply C) t)
    (bad : Wrong hh k i C j t) : word (j.val+1) t ∈ D.words j := by
  apply (D.changed C t j).mp
  rintro eq
  rcases bad with ⟨yes,off⟩|⟨no,on⟩
  · exact Bool.noConfusion ((ok.yes j yes).symm.trans (eq.trans off))
  exact Bool.noConfusion ((ok.no j no).symm.trans (eq.trans on))

theorem thin_of {D : Patch m q} (small : D.Small L)
    (ok : ∀ t, X t → Correct hh k i (D.apply C) t) : Thin hh k i C X L := by
  classical
  intro j
  have sub : mistakes hh k i C X j ⊆ ↑(D.words j).toFinset := by
    rintro _ ⟨t,x,bad,rfl⟩
    exact List.mem_toFinset.mpr (needed (ok t x) bad)
  apply (Set.encard_mono sub).trans
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr ((List.toFinset_card_le _).trans (small.size j))

theorem list_of (real : Real hh k i X) (few : Thin hh k i C X L) (j : Slot q) :
    ∃ ws : List (Word m (j.val+1)), ws.length ≤ L ∧ (∀ v ∈ ws, Fits q v) ∧
      ∀ v, v ∈ ws ↔ v ∈ mistakes hh k i C X j := by
  classical
  obtain ⟨fin,le⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp (few j)
  have eq (v) : v ∈ fin.toFinset.toList ↔ v ∈ mistakes hh k i C X j :=
    mem_toList.trans fin.mem_toFinset
  refine ⟨fin.toFinset.toList,?_,?_,eq⟩
  · rw [length_toList,← Set.ncard_eq_toFinset_card _ fin]
    exact le
  intro v mem
  obtain ⟨t,x,_,rfl⟩ := (eq _).mp mem
  exact fits_real j.isLt (real _ x).1

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
