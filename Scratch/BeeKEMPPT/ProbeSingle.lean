module

public import Proofs.BeeKEM.PPT.Frontier
public import Proofs.BeeKEM.Security.PhasePrivateSingleReduce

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

#check Sizes.height
#check unary_clog
#check unary_clog'
#check Nat.clog
#check unary_add'
#check unary_mul'
#check Phase.Private.Extra.width
#check Phase.Private.Single.raw_total
#check Phase.Private.Single.raw_cap
#check Phase.Private.Single.raw_ki
#check Phase.Private.Single.raw_once
#check Phase.Private.Single.Once
#check Book.raw_account
#check Phase.Private.Window.Book.raw_account
#check UniformSmall.mul
#check UniformSmall.mul_poly
#check UniformSmall.mul_left
#check UniformSmall.scale
#check half_poly
#check PhasePrivate
#check Audit
#check audit_raw_small
#check RawProtocol.work
#check Protocol
#check Phase.Private.raw_reliable
#check rawBad
#check SingleChallenge
#check Phase.Private.measurable
end Proofs.BeeKEM.Security.PPT.Frontier.Fields
