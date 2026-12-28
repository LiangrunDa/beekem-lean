module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Family

open Programs (bits)
open Roster.Codes (series Windows)
open Meter.Actor (originals tagged RawPrice FlexPrice)
open Lottery (RawPolicy FlexPolicy)

open Proofs.BeeKEM.Security.Batch.Path
open Common.Route (Valid Complete RawMatch FlexMatch)

variable {P : Nat → Suite} {m q h n u : Nat → Nat} (hh : ∀ z, 0 < h z)
    (plain : Raw P m) (charged : Tagged P m q)
local notation "B" => bits n
local notation "σ" => States P m n
local notation "V" => Roster.Codes.check m q
local notation "J" => series m q

theorem raw_match (ok : Fits plain q u) (K : ∀ z, Keys (P z)) (z k : Nat) (_ : 1 ≤ k)
    (s : Fin 1) : RawMatch (rawPath hh plain q z k) (Common.Route.branch (J z k) s)
      (K z) (rawPick hh plain q z k s) :=
  ((plain z).opening.local_choice (hh z) k (ok z).fits s).raw _

theorem flex_match (ok : FitsTags charged u) (K : ∀ z, Keys (P z)) (z k : Nat) (_ : 1 ≤ k)
    (s : Fin 1) : FlexMatch (flexPath hh charged z k) (Common.Route.branch (J z k) s)
      (K z) (flexPick hh charged z k s) :=
  Common.Route.Adaptive.tags_match (fun t ↦
    (charged z t).value.opening.local_choice (hh z) k (ok z t).2.fits s) _

theorem raw_permits (pq : PolyBound q) (pu : PolyBound u) (ok : Fits plain q u)
    {X : RawPolicy P B m σ} (permit : X.player (plainCode plain n)) :
    RawPolicy.Allowed X q (plainCode plain n) :=
  ⟨permit, _, Driver.charge_poly pq pu, raw_price _ ok⟩

theorem flex_permits (pq : PolyBound q) (pu : PolyBound u) (ok : FitsTags charged u)
    {X : FlexPolicy P B m q σ} (permit : X.player (taggedCode charged n)) :
    FlexPolicy.Allowed X (taggedCode charged n) :=
  ⟨permit, _, Driver.charge_poly pq pu, flex_price _ ok⟩

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit} {K : ∀ z, Keys (P z)}
    (v : Dual.Consistent K S) (e : ∀ z, (P z).SK ↪ Bits (n z+1))

theorem raw_valid (ok : Fits plain q u) :
    Valid (rawPath hh plain q) J S (fun z _ ↦ originals q (plainCode plain n) z) :=
  fun z k _ ↦ ⟨fun s ↦ ((plain z).opening.local_choice (hh z) k (ok z).fits s).stable,
    Roster.reads k (S z) _ _⟩

theorem flex_valid (ok : FitsTags charged u) :
    Valid (flexPath hh charged) J S (tagged (taggedCode charged n)) :=
  fun z k _ ↦ ⟨fun s ↦ Common.Route.Adaptive.tags_stable fun t ↦
    (charged z t).value.opening.local_choice (hh z) k (ok z t).2.fits s,
    Roster.reads k (S z) _ _⟩

include v

theorem raw_complete (ok : Fits plain q u) :
    Complete (rawPath hh plain q) J hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q (plainCode plain n) z) := by
  intro z k _
  dsimp only
  rw [raw_player plain ok z n]
  exact raw_full (hh z) (K z) (e z) k (v z) (plain z).opening (ok z).fits

theorem flex_complete (ok : FitsTags charged u)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (n z+1)) :
    Complete (flexPath hh charged) J hh K e S f (tagged (taggedCode charged n)) := by
  intro z k _
  rw [funext (flex_player charged ok z n)]
  exact flex_full (hh z) (K z) (e z) (f z) k (v z)
    (fun ids ↦ (charged z ids).value.opening) (fun ids ↦ (ok z ids).2.fits)

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
