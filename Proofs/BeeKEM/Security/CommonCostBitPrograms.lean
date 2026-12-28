module

public import Proofs.BeeKEM.Security.CommonCostBitBroadcast
public import Proofs.BeeKEM.Security.CommonCostBitEndpoint
public import Proofs.BeeKEM.Security.CommonIntervalClipPermit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured.Programs

open IdealSecret Wide Wide.Select
open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (RawPrice FlexPrice originals tagged)
open Common.Route.Adaptive.Prefix.Span (Counted)

structure Choice (m n : Nat) where
  member : Fin (m+2)
  axis : Fin n
  vote : Bool → Bool

def point {m n : Nat} (a : Choice m n) :
    Fin (0 :: All.second m :: All.guests m).length :=
  ⟨a.member.val,by rw [List.length_cons,List.length_cons,All.size]; exact a.member.isLt⟩

abbrev States (P : Nat → Suite) (bits m : Nat → Nat) :=
  fun z ↦ Nat × State (All.People (m z)) (P z) (bits z)

variable (P : Nat → Suite) {bits m : Nat → Nat} (p r : Nat → Nat)
    (watch : Nat → Watch) (choose : ∀ z, Choice (m z) (bits z))

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m p r
local notation "σ" => States P bits m

def plain : Meter.Actor.Original P bits M σ :=
  fun z ↦ run 0 (All.second (m z)) (All.guests (m z)) (p z) (r z) (watch z)
    (point (choose z)) (choose z).axis (choose z).vote (P z)

def announced : Meter.Actor.DerivedCode P bits M Q σ :=
  fun z ↦ Meter.Actor.fixed (Q z) (plain P p r watch choose z)

theorem reads_plain (z : Nat) :
    Public.ReadsBits (originals Q (plain P p r watch choose) z) 1 :=
  run_reads _ _ _ _ _ _ _ _ _ _ _

theorem reads_tagged (z : Nat) (tags : Wide.Slot (Q z) → (P z).PK) :
    Public.ReadsBits (tagged (announced P p r watch choose) z tags) 1 :=
  reads_plain P p r watch choose z

def charge (m p r : Nat → Nat) := fun z ↦ price (Broadcast.Family.budget m p r z+1)

theorem within_plain : RawPrice Q (charge m p r) (plain P p r watch choose) := by
  intro z
  exact run_within _ _ _ _ _ _ _ _ _ _ (by rw [All.size])

theorem within_tagged : FlexPrice (charge m p r) (announced P p r watch choose) :=
  fun z ↦ Meter.Actor.fixed_fits (within_plain P p r watch choose z)

theorem counted (z : Nat) : Counted 0 (Q z) (originals Q (plain P p r watch choose) z) := by
  have active : Policy 0 (p z) (m z) (originals Q (plain P p r watch choose) z) := by
    unfold originals plain
    rw [compiled _ _ _ _ _ _ _ _ _ _ (by rw [All.size])]
    have known := fixed_policy (P := P z) (n := bits z) (All.distinct (m z)) (p z) (r z)
      (watch z) (Adaptive.Continuation.Filtered.ballot 0 (All.second (m z)) (All.guests (m z))
        (p z) (watch z) (point (choose z)).val
        (fun y ↦ (choose z).vote (y (choose z).axis)))
    rw [All.size] at known
    exact known
  exact Counted.fixed active (capacity _ _ _) (Meter.Actor.originals_limit _ _ _)

theorem counted_tagged (z : Nat) (tags : Wide.Slot (Q z) → (P z).PK) :
    Counted 0 (Q z) (tagged (announced P p r watch choose) z tags) :=
  counted P p r watch choose z

theorem charge_poly {m p r : Nat → Nat} (pm : PolyBound m) (pp : PolyBound p)
    (pr : PolyBound r) : PolyBound (charge m p r) :=
  price_poly ((Broadcast.Family.polynomial pm pp pr).add (PolyBound.const 1))

variable (pm : PolyBound m) (pp : PolyBound p) (pr : PolyBound r)
include pm pp pr

theorem raw_permits {Y : RawPolicy P bits M σ} (permit : Y.player (plain P p r watch choose)) :
    RawPolicy.Allowed Y Q (plain P p r watch choose) :=
  ⟨permit,_,charge_poly pm pp pr,within_plain P p r watch choose⟩

theorem flex_permits {Y : FlexPolicy P bits M Q σ} (permit : Y.player (announced P p r watch choose)) :
    FlexPolicy.Allowed Y (announced P p r watch choose) :=
  ⟨permit,_,charge_poly pm pp pr,within_tagged P p r watch choose⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured.Programs
