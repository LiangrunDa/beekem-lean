module

public import Proofs.BeeKEM.PPT.Frontier.FairUp
public import Proofs.BeeKEM.PPT.Frontier.FairForced

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open FairRows
variable {d : Nat → Nat}
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary)

include b hk se time
include pos

theorem FlexClient.fair_up (client : FlexClient (channel S W m) W T) :
    UpTo (flexKI S (Varying.positive q) T)
      (magnitude (low d (Varying.positive q) S
        (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T))) := by
  have run := FlexProtocol.last_up (boxes b time) hk se (client.last_fair b pos time) (rows_time time)
  rw [Extra.flex_ki] at run
  exact run.trans (repeated pos (fun z j v ↦ Extra.flex_play (Budget m q d) T z j v))

include ph room small in
theorem FlexClient.fair_bound (client : FlexClient (channel S W m) W T) :
    FlexBound hh S T (magnitude (low d (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T))) :=
  flex_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
    (client.fair_up b hk se pos time)

include out

theorem RawClient.fair_up (client : RawClient (channel S W m) q D) :
    UpTo (rawKI S (Varying.positive q) D q)
      (magnitude (low (q := q) d (Varying.positive q) S
        (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q D j z))) := by
  have run := RawProtocol.last_up (boxes b time) hk se out (client.last_fair b pos time) (rows_time time)
  rw [Extra.raw_ki] at run
  exact run.trans (repeated pos (fun z j v ↦ funext fun _ ↦ Extra.raw_play (Budget m q d) D q z j v))

include ph room small in
theorem RawClient.fair_bound (client : RawClient (channel S W m) q D) :
    RawBound hh S D q (magnitude (low (q := q) d (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q D j z))) :=
  raw_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
    (client.fair_up b hk se out pos time)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
