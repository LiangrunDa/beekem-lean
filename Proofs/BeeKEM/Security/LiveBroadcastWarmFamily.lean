module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmDriverCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}
namespace Family

open Programs (bits)
open Roster.Codes (series Windows)
open Meter.Actor (originals tagged RawPrice FlexPrice)
open Lottery (RawPolicy FlexPolicy)

abbrev Raw (P : Nat → Suite) (m : Nat → Nat) := ∀ z, Program (P z) (m z)
abbrev Tagged (P : Nat → Suite) (m q : Nat → Nat) := ∀ z, Config (P z) (m z) (q z)
abbrev States (P : Nat → Suite) (m n : Nat → Nat) := fun z ↦ Driver.State (P z) (m z) (n z)

variable {P : Nat → Suite} {m q h n u : Nat → Nat} (hh : ∀ z, 0 < h z)
    (plain : Raw P m) (charged : Tagged P m q)
local notation "B" => bits n
local notation "σ" => States P m n
local notation "V" => Roster.Codes.check m q
local notation "J" => series m q

def plainCode (n : Nat → Nat) : Meter.Actor.Original P (bits n) m (States P m n) :=
  fun z ↦ Driver.actor (plain z) (n z)

def taggedCode (n : Nat → Nat) : Meter.Actor.DerivedCode P (bits n) m q (States P m n) :=
  fun z ids ↦ ⟨Driver.actor (charged z ids).value (n z), (charged z ids).steps+1⟩

def Fits (q u : Nat → Nat) := ∀ z, (plain z).Valid (q z) (u z)
def FitsTags (u : Nat → Nat) := ∀ z, Config.Valid (charged z) (u z)

theorem raw_player (ok : Fits plain q u) (z : Nat) (n : Nat → Nat) :
    originals q (plainCode plain n) z = (plain z).opening.act (n z) :=
  Driver.compiled (plain z) (ok z).fits _

theorem flex_player (ok : FitsTags charged u) (z : Nat) (n : Nat → Nat) (t) :
    tagged (taggedCode charged n) z t = (charged z t).value.opening.act (n z) :=
  Driver.compiled _ (ok z t).2.fits _

theorem raw_price (ok : Fits plain q u) :
    RawPrice q (fun z ↦ Driver.charge (q z) (u z)) (plainCode plain n) :=
  fun z ↦ Driver.within _ (ok z) _

theorem flex_price (ok : FitsTags charged u) :
    FlexPrice (fun z ↦ Driver.charge (q z) (u z)) (taggedCode charged n) := by
  intro z t
  refine ⟨?_, Driver.within _ (ok z t).2 _⟩
  change (charged z t).steps + 1 ≤ Driver.charge (q z) (u z)
  have := (ok z t).1
  unfold Driver.charge
  omega

def rawPath (q : Nat → Nat) : Common.Route.Routes P (Windows m) m q h :=
  fun z k ↦ Common.Route.Adaptive.select ((plain z).opening.route (hh z) k)

def flexPath : Common.Route.Routes P (Windows m) m q h :=
  fun z k ↦ Common.Route.Adaptive.tagged (Config.route (hh z) k (charged z))

def rawPick (q : Nat → Nat) : Common.Route.Meter.Originals P (Windows m) m q h (fun _ ↦ 1) :=
  fun z k _ ↦ Common.Route.Adaptive.choose ((plain z).opening.route (hh z) k)

def flexPick : Common.Route.Meter.Tagged P (Windows m) m q h (fun _ ↦ 1) :=
  fun z k _ ↦ Common.Route.Adaptive.dispatch (Config.route (hh z) k (charged z))

def rawCode (q : Nat → Nat) : Common.Route.Meter.Choose (rawPick hh plain q) :=
  fun z k _ ↦ (plain z).picker (hh z) k (q z)

def flexCode : Common.Route.Meter.ChooseTag (flexPick hh charged) :=
  fun z k _ ↦ Config.picker (hh z) k (charged z)

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pu : PolyBound u)

include pm pq ph pu

theorem raw_ready (ok : Fits plain q u) :
    Common.Route.Meter.RawReady V (rawCode hh plain q) :=
  ⟨(PolyBound.const 1).clog_two,
    ⟨_,CommonRound.Family.cost_poly pm pq,Roster.Codes.built m q⟩,
    ⟨_,Program.cost_poly pm pq ph pu,fun z k _ _ ↦ (plain z).picker_steps (hh z) k (ok z)⟩⟩

theorem flex_ready (ok : FitsTags charged u) :
    Common.Route.Meter.FlexReady V (flexCode hh charged) :=
  ⟨(PolyBound.const 1).clog_two,
    ⟨_,CommonRound.Family.cost_poly pm pq,Roster.Codes.built m q⟩,
    ⟨_,Config.cost_poly pm pq ph pu,
      fun z k _ _ ↦ Config.picker_steps (hh z) k (charged z) (ok z)⟩⟩

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
