module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingTriadLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad

open IdealSecret Wide Wide.Select MeasureTheory Batch.Path
open Varying (height)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Polar.Stagger (Dispatch States RawFits FlexFits rawPlayer flexPlayer)
open LocalCycles.Meter
open SingleChallenge
open Oracle

variable {P : Nat → Suite} {n r d : Nat → Nat}

def width (n : Nat → Nat) := fun z ↦ n z + 1

def queries (r d : Nat → Nat) := fun z ↦ budget (r z) (d z)

theorem poly (pr : PolyBound r) (pd : PolyBound d) : PolyBound (queries r d) :=
  Binary.poly_budget (PolyBound.const 1) pr (pd.add (PolyBound.const 6))

theorem price_poly (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (fun z ↦ price (queries r d z)) :=
  ((PolyBound.const 10).mul ((poly pr pd).add (PolyBound.const 2))).add (PolyBound.const 20)

section

variable (P : Nat → Suite) (n r d : Nat → Nat) (branch : Option Bool)

def direct : Polar.Stagger.Raw P (width n) (fun _ ↦ 2) :=
  fun z ↦ dispatch (P z) (n z) (r z) (d z) branch

def tagged : Polar.Stagger.Flex P (width n) (fun _ ↦ 2) (queries r d) :=
  fun z _ ↦ ⟨direct P n r d branch z,2⟩

def plain := rawPlayer (direct P n r d branch)

def derived : Derived.Static P (width n) 2 (queries r d) :=
  Derived.plays (flexPlayer (tagged P n r d branch))

theorem direct_fits : RawFits (direct P n r d branch) (queries r d)
    (fun z ↦ price (queries r d z)) := fun _ ↦ fits _ _ _ _ _

theorem tagged_fits : FlexFits (tagged P n r d branch) (fun z ↦ price (queries r d z)) := by
  intro z t
  exact ⟨by simp only [tagged,price]; omega,fits _ _ _ _ _⟩

end

variable (A : Setup P (width n)) (pr : PolyBound r) (pd : PolyBound d)
include pr pd

theorem raw_allowed (branch : Option Bool) :
    RawPolicy.Allowed (Roster.rawPolicy A (fun _ ↦ 2)) (queries r d)
      (Polar.Stagger.original (direct P n r d branch)) :=
  Roster.raw_allowed A (poly pr pd) (price_poly pr pd) (direct_fits P n r d branch)

theorem flex_allowed (branch : Option Bool) :
    FlexPolicy.Allowed (Roster.flexPolicy A (fun _ ↦ 2) (queries r d))
      (Polar.Stagger.tagged (tagged P n r d branch)) :=
  Roster.flex_allowed A (poly pr pd) (price_poly pr pd) (tagged_fits P n r d branch)

theorem raw_class (branch : Option Bool) :
    RawClass (Roster.rawPolicy A (fun _ ↦ 2)) (queries r d) (plain P n r d branch) :=
  ⟨_,raw_allowed A pr pd branch,(direct_fits P n r d branch).value⟩

theorem flex_class (branch : Option Bool) :
    FlexClass (Roster.flexPolicy A (fun _ ↦ 2) (queries r d))
      (Derived.actors (derived P n r d branch)) := by
  rw [derived,Derived.actors_plays]
  exact ⟨_,flex_allowed A pr pd branch,(tagged_fits P n r d branch).value⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad
