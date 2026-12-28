module

public import Proofs.BeeKEM.PPT.Frontier.Books
public import Proofs.BeeKEM.PPT.Routes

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
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include p hk se ph room small

theorem mirror_tagged (d : Nat)
    (logs : Tested (q := q) d (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T))
    (work : FlexWork p (p.size.positions (p.size.mirror d))
      (listedFlex (mirrorBook m q d) S (fun _ ↦ T))) :
    FlexSecure hh S T :=
  mirror_flex (bounded p.size.members) (bounded p.size.queries) ph room small d logs
    (work.gaps hk se)

theorem mirror_original (d : Nat) (out : Root S W)
    (logs : Tested (q := q) d (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun _ j z _ ↦ rawPlayer q A j z))
    (work : RawWork p (p.size.positions (p.size.mirror d))
      (listedRaw (mirrorBook m q d) S (fun _ ↦ A))) :
    RawSecure hh S A q :=
  mirror_raw (bounded p.size.members) (bounded p.size.queries) ph room small d logs
    (work.gaps hk se out)

theorem checkpoint_tagged
    (logs : Notified (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T))
    (work : FlexWork p (p.size.positions p.size.checkpoints)
      (listedFlex (checkpointBook m q) S (fun _ ↦ T))) :
    FlexSecure hh S T :=
  checkpoint_flex (bounded p.size.members) (bounded p.size.queries) ph room small logs
    (work.gaps hk se)

theorem checkpoint_original (out : Root S W)
    (logs : Notified (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun _ j z _ ↦ rawPlayer q A j z))
    (work : RawWork p (p.size.positions p.size.checkpoints)
      (listedRaw (checkpointBook m q) S (fun _ ↦ A))) :
    RawSecure hh S A q :=
  checkpoint_raw (bounded p.size.members) (bounded p.size.queries) ph room small logs
    (work.gaps hk se out)

open MirrorExample (Policies Plans)

theorem recovery_tagged (d : Nat) (B : Policies P bits m q r)
    (fit : ∀ z i tags, MirrorExample.Fits ((B z i).value tags).value (q z) d)
    (work : FlexWork p (p.size.positions (p.size.mirror d))
      (listedFlex (mirrorBook m q d) S (fun _ ↦ MirrorExample.flex B))) :
    FlexSecure hh S (MirrorExample.flex B) :=
  mirror_tagged p hk se ph room small d (MirrorExample.flex_tested B fit) work

theorem recovery_original (d : Nat) (out : Root S W) (B : Plans P bits m r)
    (fit : ∀ z i, MirrorExample.Fits (B z i).value (q z) d)
    (work : RawWork p (p.size.positions (p.size.mirror d))
      (listedRaw (mirrorBook m q d) S (fun _ ↦ MirrorExample.raw B))) :
    RawSecure hh S (MirrorExample.raw B) q :=
  mirror_original p hk se ph room small d out (MirrorExample.raw_tested B fit) work

end Proofs.BeeKEM.Security.PPT.Frontier
