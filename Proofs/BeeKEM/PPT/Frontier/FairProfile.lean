module

public import Proofs.BeeKEM.PPT.Frontier.FairSecurity
public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileSplit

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
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

variable {d : Nat → Nat} (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary)

include b hk se time pos

theorem FlexClient.profile (client : FlexClient (channel S W m) W T) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Sampler.Profile.remainder (sampler m q r) d (Varying.positive q) S
        (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let H := (sampler m q r).plan d pos
  let V := Extra.expand (Budget m q d) T
  have exec : FlexProtocol (inputs p time) H (fun _ ↦ V) false :=
    client.control.fair b pos time false
  have eq := Sampler.Profile.equation (sampler m q r) d (Varying.positive q) S
    (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) (flexPlayer V) pos
    (fun j ↦ Actor.tagged_limit (fix T j))
    (fun z j v ↦ Extra.flex_play (Budget m q d) T z j v)
  rw [← eq, ← Extra.flex_total (Budget m q d)]
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have gaps := (exec.work (boxes b time) (rows_time time)).gaps hk se
  exact Common.scale pq (Varying.poly_height pq) (bounded (rows_time time))
    (audit_flex_small pm pq H (fun _ ↦ V) false gaps)
    (H.flex_account (Varying.positive q) S (fun _ ↦ V) (fun _ ↦ Nat.lt_succ_self _))

include out

theorem RawClient.profile (client : RawClient (channel S W m) q D) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Sampler.Profile.remainder (sampler m q r) d (Varying.positive q) S
        (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q D j z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let H := (sampler m q r).plan d pos
  let V := Extra.expand (Budget m q d) D
  have exec : RawProtocol (inputs p time) H (fun _ ↦ V) false :=
    client.control.fair b pos time false
  have eq := Sampler.Profile.equation (sampler m q r) d (Varying.positive q) S
    (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q D j z)
    (fun j z _ ↦ rawPlayer q V j z) pos (fun j z _ ↦ Actor.originals_limit q (fix D j) z)
    (fun z j v ↦ funext fun _ ↦ Extra.raw_play (Budget m q d) D q z j v)
  rw [← eq, ← Extra.raw_total (Budget m q d)]
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have gaps := (exec.work (boxes b time) (rows_time time)).gaps hk se out
  exact Common.scale pq (Varying.poly_height pq) (bounded (rows_time time))
    (audit_raw_small pm pq H (fun _ ↦ V) false gaps)
    (H.raw_account (Varying.positive q) S (fun _ ↦ V) (fun _ ↦ Nat.lt_succ_self _))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
