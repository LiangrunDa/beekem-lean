module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedCoord

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Neighborhood (Coord)
open AncestorCheck (clash)
open Finset

variable {i j : Slot q} {t : Transcript (User m)} {x : User m} {s : View}

open Lineage (leafAddress)
open HeaderLog (Equality Faithful label)

variable {same : Equality m q h} {a : Coord m q}

def Found (hh : 0 < h) (same : Equality m q h) (i : Slot q)
    (front : List (Query (User m))) (a : Coord m q) :=
  ∃ y d, Query.update y d ∈ front ∧ i.val+1 < d ∧
    same (leafAddress hh a) (leafAddress hh (.inr (Repeated.slot q d))) = true

def Flagged (hh : 0 < h) (same : Equality m q h) (k : Nat)
    (i : Slot q) (t : Transcript (User m)) (a : Coord m q) :=
  ∃ front x s rest u, t.log = front ++ .compromise x s :: rest ∧
    clash (Profile.through m h i) t k x s u ∧ coord x u = a ∧ ¬ Found hh same i front a

noncomputable def flags (hh : 0 < h) (same : Equality m q h) (k : Nat)
    (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) := by
  classical
  exact univ.filter (Flagged hh same k i t)

theorem mem_flags {hh : 0 < h} :
    a ∈ flags hh same k i t ↔ Flagged hh same k i t a := by
  classical
  simp only [flags,mem_filter,mem_univ,true_and]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (seed : Draw P m q h)
    {p : P.PK}

local notation "D" => generate m q h hh K e

theorem key_eq (a : Coord m q) : key hh seed a = table seed (leafAddress hh a) := by
  cases a <;> rfl

theorem found_iff (ok : Faithful same (table seed)) (front : List (Query (User m))) :
    Found hh same i front a ↔ Available D seed (i.val+1) front (key hh seed a) := by
  simp only [Found,Available,rotation,ok _ _,key_eq]

theorem flagged_iff (ok : Faithful same (table seed)) :
    Remaining D seed (i.val+1) k t.log p ↔ p ∈ (flags hh same k i t).image (key hh seed) := by
  constructor
  · rintro ⟨front,x,s,rest,cut,old,no⟩
    obtain ⟨u,bad,rfl⟩ := (early_coord hh K e seed (t := t)).mp old
    exact mem_image.mpr ⟨_,mem_flags.mpr ⟨front,x,s,rest,u,cut,bad,rfl,
      mt (found_iff hh K e seed ok front).mp no⟩,rfl⟩
  intro mem
  obtain ⟨a,seen,rfl⟩ := mem_image.mp mem
  obtain ⟨front,x,s,rest,u,cut,bad,rfl,no⟩ := mem_flags.mp seen
  exact ⟨front,x,s,rest,cut,(early_coord hh K e seed (t := t)).mpr ⟨u,bad,rfl⟩,
    mt (found_iff hh K e seed ok front).mpr no⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
