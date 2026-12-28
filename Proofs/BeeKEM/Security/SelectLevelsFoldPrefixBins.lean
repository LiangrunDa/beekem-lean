module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixFinite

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

def bin (g : Subtype X → Fin B) (w : Fin B) (t : Transcript (User m)) : Prop :=
  ∃ x : X t, g ⟨t,x⟩ = w

def Groups (hh : 0 < h) (k : Nat) (i : Slot q) (base : Fin B → Policy m q)
    (X : Transcript (User m) → Prop) (L : Nat) : Prop :=
  ∃ g : Subtype X → Fin B, ∀ w,
    Compatible hh k i (bin g w) ∧ Thin hh k i (base w) (bin g w) L

def Directory (hh : 0 < h) (k : Nat) (i : Slot q) (base : Fin B → Policy m q)
    (X : Transcript (User m) → Prop) (L : Nat) : Prop :=
  ∃ D : Fin B → Patch m q, (∀ w, (D w).Small L) ∧
    ∀ t, X t → ∃ w, Covers (((D w).policy (base w) i).atLog t) hh k i t

theorem Real.bin (real : Real hh k i X) (g : Subtype X → Fin B) (w : Fin B) :
    Real hh k i (Prefix.bin g w) := fun t x ↦ real t x.choose

theorem directory_iff :
    Directory hh k i base X L ↔ ∃ g : Subtype X → Fin B, ∀ w,
      Repairs hh k i (base w) (bin g w) L := by
  constructor
  · rintro ⟨D,small,all⟩
    choose g pos using fun t : Subtype X ↦ all t.val t.property
    refine ⟨g,fun w ↦ ⟨D w,small w,?_⟩⟩
    rintro t ⟨x,rfl⟩
    exact pos ⟨t,x⟩
  rintro ⟨g,ok⟩
  unfold Repairs at ok
  choose D small all using ok
  exact ⟨D,small,fun t x ↦ ⟨g ⟨t,x⟩,all _ t ⟨x,rfl⟩⟩⟩

theorem groups_iff (real : Real hh k i X) :
    Groups hh k i base X L ↔ Directory hh k i base X L := by
  rw [directory_iff,Groups]
  exact exists_congr fun g ↦ forall_congr' fun w ↦ (patch_iff (real.bin g w)).symm

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
