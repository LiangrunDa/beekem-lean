module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open Dynamic.Picker (Selector Memory)
open Programs (bits)
open Meter.Actor (originals tagged RawPrice FlexPrice)
open Common.Route (Initial Tags)
open Lottery (RawPolicy FlexPolicy)

open Common.Route (Routes RawMatch FlexMatch Valid Complete)
open Proofs.BeeKEM.Security.Batch.Path

variable {P : Nat → Suite} {m limit u n : Nat → Nat}
    (q h : Nat → Nat) (plan : Tables m limit) (sel : Selectors P m limit)
    (tag : Headers P m limit q) (vote : Nat → Bool → Bool)
local notation "A" => originals q (plain n plan sel vote)
local notation "B'" => tagged (announced q n plan tag vote)

def rawPath : Routes P (Windows m) m q h :=
  fun z _ ↦ Common.Route.initial (choose (plan z) (sel z))

def flexPath : Routes P (Windows m) m q h :=
  fun z _ ↦ Common.Route.header (fun t ↦ choose (plan z) (tag z t))

def Regular (a : ∀ z, User (m z)) :=
  ∀ z x, (choose (plan z) (sel z) x).founder = a z

def Consistent :=
  ∀ z ids x y, (choose (plan z) (tag z ids) x).founder =
    (choose (plan z) (tag z ids) y).founder

variable (K : ∀ z, Keys (P z))

theorem raw_match (a : ∀ z, User (m z)) (same : Regular plan sel a)
    (z k : Nat) (_ : 1 ≤ k) (i : Fin 1) :
    RawMatch (rawPath q h plan sel z k) (Common.Route.branch (series m q z k) i)
      (K z) (rawPick q h plan sel a z k i) :=
  Roster.raw_match k (K z) (a z) _ (same z) i

theorem flex_match (same : Consistent q plan tag) (z k : Nat) (_ : 1 ≤ k) (i : Fin 1) :
    FlexMatch (flexPath q h plan tag z k) (Common.Route.branch (series m q z k) i)
      (K z) (flexPick q h plan tag z k i) :=
  Roster.flex_match k (K z) (leader q plan tag z) (fun ids ↦ choose (plan z) (tag z ids))
    (fun ids x ↦ same z ids x (fun _ ↦ ids 0)) i

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (n z+1))

theorem raw_valid : Valid (rawPath q h plan sel) (series m q) S (fun z _ ↦ A z) :=
  fun z k _ ↦ ⟨fun _ ↦ Common.Route.initial_stable _ _, reads k (S z) _ _⟩

theorem flex_valid : Valid (flexPath q h plan tag) (series m q) S B' :=
  fun z k _ ↦ ⟨fun _ ↦ Common.Route.header_stable _ _, reads k (S z) _ _⟩

theorem raw_complete (fit : Fits q plan) :
    Complete (rawPath q h plan sel) (series m q) hh K e S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) :=
  fun z k _ ↦ raw_full k (S z) (hh z) (K z) (e z)
    (raw_policy _ _ _ _ _ fit z) (Meter.Actor.originals_limit _ _ _)

theorem flex_complete (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits n z))
    (fit : Fits q plan) :
    Complete (flexPath q h plan tag) (series m q) hh K e S f B' :=
  fun z k _ ↦ flex_full k (S z) (f z) (hh z) (K z) (e z)
    (flex_policy _ _ _ _ _ fit z) (Meter.Actor.tagged_limit _ _)

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
