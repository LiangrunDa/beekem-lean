module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedFlags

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

noncomputable def width (hh : 0 < h) (same : Equality m q h) (k : Nat)
    (i : Slot q) (t : Transcript (User m)) :=
  ((flags hh same k i t).image (fun a ↦ HeaderLog.label same (leafAddress hh a))).card

variable (hh : 0 < h)

theorem width_le :
    width hh same k i t ≤ (flags hh same k i t).card :=
  card_image_le

theorem labels (seed : Draw P m q h) (ok : Faithful same (table seed)) :
    ((flags hh same k i t).image (key hh seed)).card = width hh same k i t := by
  obtain ⟨read,inj,eq⟩ := ok.read
  unfold width
  rw [← card_image_of_injective _ inj,image_image]
  congr 1
  apply image_congr
  intro a _
  exact (key_eq hh seed a).trans (eq _).symm

variable (K : Keys P) (e : P.SK ↪ Bits n) (seed : Draw P m q h)
    {p : P.PK}

local notation "D" => generate m q h hh K e

variable (f : Transform (Draw P m q h) n) (k : Nat) (w : Nat → Bool)
    (y : Nat → Bits n) (A : Veil.Player (User m) P n) (i : Slot q)

local notation "tapeLog" => Game.run (Source.game (Data.derived D f)) A k w (seed,y)

theorem trace_image (ok : Faithful same (table seed)) :
    (trace (i.val+1) D f k (seed,y) w A).toFinset =
      (flags hh same k i (tapeLog)).image (key hh seed) := by
  ext p
  rw [List.mem_toFinset,remaining_iff]
  exact flagged_iff hh K e seed ok

theorem trace_card (ok : Faithful same (table seed)) :
    (trace (i.val+1) D f k (seed,y) w A).toFinset.card = width hh same k i (tapeLog) := by
  rw [trace_image hh K e seed f k w y A i ok,labels hh seed ok]

theorem distinct_count (ok : Faithful same (table seed)) :
    (trace (i.val+1) D f k (seed,y) w A).eraseDups.length = width hh same k i (tapeLog) := by
  rw [FirstKey.card_order,trace_card hh K e seed f k w y A i ok]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
