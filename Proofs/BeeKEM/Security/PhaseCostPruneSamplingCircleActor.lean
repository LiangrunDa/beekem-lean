module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open SingleChallenge
open HeldOut (Trace)
open Polar.Stagger (Local Routes field fields programs)
open LocalCycles (Row Reached base history)
open Phase.Auto (Cuts)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Varying (height)
open Oracle
open Sampling.Roster (bucket Scored)
open Polar.Stagger.Roster (schedule)
open FixedCoins (Adequate)
open Wide.Select.Meter (Actor)
open Growing.All (People)
open Polar.Stagger (rawPlayer flexPlayer)
open LocalCycles.Meter
open Polar.Stagger (RawFits FlexFits)

variable {P : Nat → Suite} {m n r d h : Nat → Nat}

abbrev width := Triad.width

def seats (m : Nat → Nat) := fun z ↦ m z+1

def queries (m r d : Nat → Nat) := fun z ↦ budget (m z) (r z) (d z)

def fees (m r d : Nat → Nat) := fun z ↦ price (m z) (queries m r d z)

abbrev Marks (m : Nat → Nat) := ∀ z, Mark (m z)

theorem poly_seats (pm : PolyBound m) : PolyBound (seats m) := Binary.poly pm

theorem poly (pm : PolyBound m) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (queries m r d) :=
  Binary.poly_budget pm pr (((PolyBound.const 2).mul (pm.add (PolyBound.const 2))).add pd)

theorem poly_fees (pm : PolyBound m) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (fees m r d) :=
  (((PolyBound.const 12).mul (pm.add (PolyBound.const 2))).add
    ((PolyBound.const 24).mul ((poly pm pr pd).add (PolyBound.const 2)))).add (PolyBound.const 32)

section

variable (P : Nat → Suite) (n r d : Nat → Nat) (branch : Marks m)

def direct : Polar.Stagger.Raw P (width n) (seats m) :=
  fun z ↦ dispatch (P z) (n z) (m z) (r z) (d z) (branch z)

def withTags : Polar.Stagger.Flex P (width n) (seats m) (queries m r d) :=
  fun z _ ↦ ⟨direct P n r d branch z,2⟩

def plain := rawPlayer (direct P n r d branch)

def derived := flexPlayer (withTags P n r d branch)

theorem direct_fits : RawFits (direct P n r d branch) (queries m r d) (fees m r d) :=
  fun _ ↦ fits _ _ _ _ _ _

theorem tags_fits : FlexFits (withTags P n r d branch) (fees m r d) := by
  intro z _
  exact ⟨by simp only [withTags,fees,price]; omega,fits _ _ _ _ _ _⟩

end

variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (width n z)}
    {f : ∀ z, Transform (Draw (P z) (seats m z) (queries m r d z) (h z)) (width n z)}

theorem cover (branch : Marks m) :
    Cover (0+2) hh K e f (derived P n r d branch) := by
  intro z k _
  refine ⟨fun _ ↦ m z,?_⟩
  intro tag w ω D x accepted
  have invited := (parallel D (f z) k (r z) (d z) (branch z) w ω).participants
  change addCount x.log = m z+1 at invited
  refine ⟨Roster.scored (direct P n r d branch z).routes D (f z) k w ω accepted,0,?_⟩
  rw [bucket,invited,Nat.add_sub_cancel]

theorem cover_plain (branch : Marks m) :
    Cover (q := queries m r d) (0+2) hh K e f (fun z _ ↦ plain P n r d branch z) :=
  cover branch

variable (A : Setup P (width n)) (pm : PolyBound m) (pr : PolyBound r) (pd : PolyBound d)
include pm pr pd

theorem raw_allowed (branch : Marks m) :
    RawPolicy.Allowed (Roster.rawPolicy A (seats m)) (queries m r d)
      (Polar.Stagger.original (direct P n r d branch)) :=
  Roster.raw_allowed A (poly pm pr pd) (poly_fees pm pr pd) (direct_fits P n r d branch)

theorem flex_allowed (branch : Marks m) :
    FlexPolicy.Allowed (Roster.flexPolicy A (seats m) (queries m r d))
      (Polar.Stagger.tagged (withTags P n r d branch)) :=
  Roster.flex_allowed A (poly pm pr pd) (poly_fees pm pr pd) (tags_fits P n r d branch)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
