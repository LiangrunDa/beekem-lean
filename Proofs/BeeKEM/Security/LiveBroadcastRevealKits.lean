module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealKit
public import Proofs.BeeKEM.Security.CommonIntervalClipRevealActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Coded

open Common.Route.Adaptive.Prefix
open Meter.Actor (originals tagged)
open OpeningReads.Family (BitsN)
open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {m n q h u : Nat → Nat} (A : Raw P n m) (D : Tagged P n m q)

def plainKit (q : Nat → Nat) :
    Auto.Meter.PlainKit P (OpeningReads.Family.States P n m) (BitsN n) m q (fun _ ↦ 1) :=
  fun z _ ↦ Program.kit (plainInputs A z) (q z)

def taggedKit :
    Auto.Meter.TaggedKit P (OpeningReads.Family.States P n m) (BitsN n) m q (fun _ ↦ 1) :=
  fun z _ ↦ Program.kit (D z) (q z)

theorem raw_kit (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u) (ok : Fits A q u) :
    Auto.Meter.Fast (plainKit A q) :=
  ⟨_,Program.poly pm pq (pu.add (PolyBound.const 1)),
    fun z _ _ ↦ Program.within _ (plain_fits A ok z)⟩

theorem flex_kit (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u) (ok : FitsTags D u) :
    Auto.Meter.Fast (taggedKit D) :=
  ⟨_,Program.poly pm pq pu,fun z _ _ ↦ Program.within _ (ok z)⟩

theorem raw_actor (ok : Fits A q u) :
    originals q (plainCode A) = OpeningReads.Family.raw (fun z ↦ (A z).design) :=
  funext (raw_player A ok)

theorem flex_actor (ok : FitsTags D u) :
    tagged (taggedCode D) = OpeningReads.Family.flex (fun z t ↦ (D z t).value.design) :=
  funext fun z ↦ funext (flex_player D ok z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (n z+1)}
    {S : ∀ z, Sources (P z) Unit}
    {enc : ∀ z, (P z).DK → Bits (n z+1)} {decode : ∀ z, Bits (n z+1) → (P z).SK}

theorem raw_rare (ok : Fits A q u) :
    Auto.ExceptionsRare (Auto.lift (Auto.Meter.scheme (plainKit A q))) hh K e S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q (plainCode A) z) := by
  rw [raw_actor A ok]
  exact OpeningReads.Family.raw_rare (fun z ↦ (A z).design) (fun z ↦ (ok z).queries)

theorem flex_rare (ok : FitsTags D u) :
    Auto.ExceptionsRare (Auto.Meter.scheme (taggedKit D)) hh K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) (tagged (taggedCode D)) := by
  rw [flex_actor D ok]
  exact OpeningReads.Family.flex_rare (fun z t ↦ (D z t).value.design)
    (fun z t ↦ (ok z t).2.queries)

end Coded

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
