module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentLayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (Graded forced level want)
open Strata (above below debt)
open Exposure (fee)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {c u : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {A B : Seed m q h}

def fixed (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  (high hh i t (d+1)).card + (low h k i t d).card

def rise (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  (high hh i t d).card - (high hh i t (d+1)).card

def fall (h k : Nat) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  (low h k i t (d+1)).card - (low h k i t d).card

def offset (b r y z : Nat) :=
  min ((y-r) + (z-b*r)) ((z-r) + (y-b*r))

def price (hh : 0 < h) (k b r : Nat) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  fixed hh k i t d + offset b r (rise hh i t d) (fall h k i t d)

variable (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h) (l : Fin h)

local notation "L" => forced hh k i t (lower m q l)
local notation "U" => forced hh k i t (upper m q l)

include top

theorem common_cost : ((L) ∩ (U)).card = fixed hh k i t l.val := by
  have sub := high_sub (i := i) (t := t) hh l.val
  have inc := low_sub (i := i) (t := t) h k l.val
  have apart := disjoint hh top l.val
  have eq : (L) ∩ (U) = high hh i t (l.val+1) ∪ low h k i t l.val := by
    ext c
    have off : c ∈ high hh i t l.val → c ∈ low h k i t (l.val+1) → False :=
      fun y ↦ disjoint_left.mp apart y
    have f := @sub c
    have g := @inc c
    simp only [lower,upper,forced_anchor,Fin.val_castSucc,Fin.val_succ,mem_union,mem_inter]
    tauto
  rw [eq,card_union_of_disjoint (Disjoint.mono sub inc apart),fixed]

theorem lower_only : ((L) \ (U)).card = rise hh i t l.val := by
  have inc := low_sub (i := i) (t := t) h k l.val
  have eq : (L) \ (U) = high hh i t l.val \ high hh i t (l.val+1) := by
    ext c
    have off : c ∈ high hh i t l.val → c ∈ low h k i t (l.val+1) → False :=
      fun y ↦ disjoint_left.mp (disjoint hh top l.val) y
    have g := @inc c
    simp only [lower,upper,forced_anchor,Fin.val_castSucc,Fin.val_succ,mem_union,mem_sdiff]
    tauto
  rw [eq,card_sdiff_of_subset (high_sub hh _),rise]

theorem upper_only : ((U) \ (L)).card = fall h k i t l.val := by
  have sub := high_sub (i := i) (t := t) hh l.val
  have eq : (U) \ (L) = low h k i t (l.val+1) \ low h k i t l.val := by
    ext c
    have off : c ∈ high hh i t l.val → c ∈ low h k i t (l.val+1) → False :=
      fun y ↦ disjoint_left.mp (disjoint hh top l.val) y
    have f := @sub c
    simp only [lower,upper,forced_anchor,Fin.val_castSucc,Fin.val_succ,mem_union,mem_sdiff]
    tauto
  rw [eq,card_sdiff_of_subset (low_sub h k _),fall]

theorem price_eq :
    min (charge b r (L) (U)) (charge b r (U) (L)) = price hh k b r i t l.val := by
  rw [charge,charge,inter_comm (U),common_cost hh top l,lower_only hh top l,
    upper_only hh top l,price,offset,add_assoc,add_assoc,min_add_add_left]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
