module

public import Proofs.BeeKEM.PPT.Frontier.ProgramsGame
public import Proofs.BeeKEM.PPT.Frontier.Honest

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {C : Local}
    {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {hh : ∀ z, 0 < h z}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

open Fields Phase.Private.Window
open Residual (magnitude)

inductive FlexRoute (p : Inputs S W m q r) (T : Tagged P bits m q σ r) : Prop
  | publicOnly
      (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1))
      (ok : FlexProtocol p (singleRow m q) (flexView S T) false)
  | direct {L w : Nat → Nat} (H : Book m q L w)
      (rows : ComputableInPolyTime L encUnary encUnary)
      (ok : FlexProtocol p H (fun _ ↦ T) false)
      (small : UniformSmall (magnitude (H.residual (Varying.positive q) S
        (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T))))
  | ideal {L w : Nat → Nat} (H : Book m q L w)
      (rows : ComputableInPolyTime L encUnary encUnary)
      (ok : ∀ c, FlexProtocol p H (Last.tagOnly T) c)
      (mostly : H.FlexMostly (Varying.positive q) S r T)

theorem FlexRoute.mirror {p : Inputs S W m q r} (d : Nat)
    (logs : Tested (q := q) d (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T))
    (ok : FlexProtocol p (mirrorBook m q d) (fun _ ↦ T) false) : FlexRoute p T :=
  .direct _ (p.size.mirror d) ok (uniform_of_zero (mirror_zero r logs))

theorem FlexRoute.checkpoint {p : Inputs S W m q r}
    (logs : Notified (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T))
    (ok : FlexProtocol p (checkpointBook m q) (fun _ ↦ T) false) : FlexRoute p T :=
  .direct _ p.size.checkpoints ok (uniform_of_zero (checkpoint_zero r logs))

inductive RawRoute (p : Inputs S W m q r) (A : Phase.Private.Original P bits m σ r) : Prop
  | publicOnly
      (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1))
      (ok : RawProtocol p (singleRow m q) (rawView S q A) false)
  | direct {L w : Nat → Nat} (H : Book m q L w)
      (rows : ComputableInPolyTime L encUnary encUnary)
      (ok : RawProtocol p H (fun _ ↦ A) false)
      (small : UniformSmall (magnitude (H.residual (Varying.positive q) S
        (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q A j z))))
  | ideal {L w : Nat → Nat} (H : Book m q L w)
      (rows : ComputableInPolyTime L encUnary encUnary)
      (ok : ∀ c, RawProtocol p H (Last.plainOnly q A) c)
      (mostly : H.RawMostly (Varying.positive q) S r A)

theorem RawRoute.mirror {p : Inputs S W m q r} (d : Nat)
    (logs : Tested (q := q) d (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun _ j z _ ↦ rawPlayer q A j z))
    (ok : RawProtocol p (mirrorBook m q d) (fun _ ↦ A) false) : RawRoute p A :=
  .direct _ (p.size.mirror d) ok (uniform_of_zero (mirror_zero r logs))

theorem RawRoute.checkpoint {p : Inputs S W m q r}
    (logs : Notified (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun _ j z _ ↦ rawPlayer q A j z))
    (ok : RawProtocol p (checkpointBook m q) (fun _ ↦ A) false) : RawRoute p A :=
  .direct _ p.size.checkpoints ok (uniform_of_zero (checkpoint_zero r logs))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem security_tagged {p : Inputs S W m q r} (box : Boxes p)
    (hk : HKR S W) (se : SingleCPA S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError) (route : FlexRoute p T) : FlexSecure hh S T := by
  cases route with
  | publicOnly only ok =>
    exact secure_tagged p hk se ph room small only (ok.work box (.const 1))
  | direct H rows ok residual =>
    exact via_book_tagged p hk se ph room small H rows (ok.work box rows) residual
  | ideal H rows ok mostly =>
    exact ideal_tagged p hk se ph room small H rows (fun c ↦ (ok c).work box rows) mostly

theorem security_original {p : Inputs S W m q r} (box : Boxes p)
    (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError) (route : RawRoute p A) : RawSecure hh S A q := by
  cases route with
  | publicOnly only ok =>
    exact secure_original p hk se ph room small out only (ok.work box (.const 1))
  | direct H rows ok residual =>
    exact via_book_original p hk se ph room small H rows out (ok.work box rows) residual
  | ideal H rows ok mostly =>
    exact ideal_original p hk se ph room small H rows out (fun c ↦ (ok c).work box rows) mostly

end Proofs.BeeKEM.Security.PPT.Frontier
