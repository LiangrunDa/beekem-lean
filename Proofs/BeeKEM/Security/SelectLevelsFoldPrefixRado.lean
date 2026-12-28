module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixBins
public import Mathlib.Combinatorics.Compactness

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

variable {B : Nat} {base : Fin B → Policy m q}

def Batches (hh : 0 < h) (k : Nat) (i : Slot q) (base : Fin B → Policy m q)
    (X : Transcript (User m) → Prop) (L : Nat) : Prop :=
  ∀ S : Finset (Subtype X), ∃ D : Fin B → Patch m q, (∀ w, (D w).Small L) ∧
    ∀ x : S, ∃ w, Covers (((D w).policy (base w) i).atLog x.val.val) hh k i x.val.val

theorem finite_iff (real : Real hh k i X) :
    Directory hh k i base X L ↔ Batches hh k i base X L := by
  classical
  constructor
  · rintro ⟨D,small,ok⟩ S
    exact ⟨D,small,fun x ↦ ok x.val.val x.val.property⟩
  intro finite
  unfold Batches at finite
  choose D small all using finite
  choose colors allOK using all
  obtain ⟨g,match_on⟩ := Finset.rado_selection_subtype (β := fun _ ↦ Fin B) colors
  apply directory_iff.mpr
  refine ⟨g,fun w ↦ (one_finite (real.bin g w)).mpr ?_⟩
  intro J
  let inc : Subtype (bin g w) → Subtype X := fun x ↦ ⟨x.val,x.property.choose⟩
  obtain ⟨T,sub,eq⟩ := match_on (J.image inc)
  refine ⟨D T w,small T w,?_⟩
  intro x mem
  let y : ↥(J.image inc) := ⟨inc x,mem_image_of_mem inc mem⟩
  have color : colors T (Set.inclusion sub y) = w := (eq y).symm.trans x.property.choose_spec
  have cover := allOK T (Set.inclusion sub y)
  rw [color] at cover
  exact cover

theorem groups_finite (real : Real hh k i X) :
    Groups hh k i base X L ↔ Batches hh k i base X L :=
  (groups_iff real).trans (finite_iff real)

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
