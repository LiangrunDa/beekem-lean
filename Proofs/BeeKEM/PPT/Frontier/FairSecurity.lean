module

public import Proofs.BeeKEM.PPT.Frontier.FairRisk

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

noncomputable def rawFairError (d : Nat → Nat) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) :=
  magnitude (FairRows.risk (q := q) d (Varying.positive q) S
    (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q D j z))

noncomputable def flexFairError (d : Nat → Nat) (S : Setup P bits) (T : Tagged P bits m q σ r) :=
  magnitude (FairRows.risk d (Varying.positive q) S
    (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T))

include b hk se

theorem FlexClient.forced_up (client : FlexClient (channel S W m) W T)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    UpTo (flexKI S (Varying.positive q) T) (flexFairError d S T) :=
  (client.fair_up b hk se pos time).mono (fun z k _ ↦ low_le z k)

include ph room small in
theorem FlexClient.forced_bound (client : FlexClient (channel S W m) W T)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    FlexBound hh S T (flexFairError d S T) :=
  flex_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
    (client.forced_up b hk se pos time)

include ph room small in
theorem FlexClient.secure_of_forced (client : FlexClient (channel S W m) W T)
    (ok : ∀ e, ∃ d, (∀ z, 0 < d z) ∧ ComputableInPolyTime d encUnary encUnary ∧
      Accuracy e (flexFairError d S T)) : FlexSecure hh S T := by
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  apply UpTo.all
  intro e
  obtain ⟨d,pos,time,acc⟩ := ok e
  exact ⟨_,acc,client.forced_up b hk se pos time⟩

include out

theorem RawClient.forced_up (client : RawClient (channel S W m) q D)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    UpTo (rawKI S (Varying.positive q) D q) (rawFairError d S D q) :=
  (client.fair_up b hk se out pos time).mono (fun z k _ ↦ low_le z k)

include ph room small in
theorem RawClient.forced_bound (client : RawClient (channel S W m) q D)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    RawBound hh S D q (rawFairError d S D q) :=
  raw_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
    (client.forced_up b hk se out pos time)

include ph room small in
theorem RawClient.secure_of_forced (client : RawClient (channel S W m) q D)
    (ok : ∀ e, ∃ d, (∀ z, 0 < d z) ∧ ComputableInPolyTime d encUnary encUnary ∧
      Accuracy e (rawFairError d S D q)) : RawSecure hh S D q := by
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  apply UpTo.all
  intro e
  obtain ⟨d,pos,time,acc⟩ := ok e
  exact ⟨_,acc,client.forced_up b hk se out pos time⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
