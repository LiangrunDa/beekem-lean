module

public import Proofs.BeeKEM.PPT.Frontier.PoolControl
public import Proofs.BeeKEM.PPT.Frontier.PoolCommon
public import Proofs.BeeKEM.PPT.Frontier.PoolSignal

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

open Training
open Levels.Family.Disclosure.Reads
open Training.Pool (Supports Share Classifier signal)

variable {U : Nat → Tagged P bits m q σ r} {B : Nat → Phase.Private.Original P bits m σ r}
    {d : Nat → Nat} {F : Pool.Signals S m q r L} {C : Classifier d}

open Pool (CommonTable CompleteTable)

include b hk se

theorem FlexControl.common_close (client : FlexControl (channel S W m) W U)
    (table : CommonTable C S true (flexActors U)) :
    Residual.Close (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)
      (unfilled S true (flexActors U)) := by
  obtain ⟨u⟩ := flex_train b client
  exact client.pool_close b hk se (Pool.generateSignals p C u (flex_bounded U))
    (Pool.shared table.share)

include out in
theorem RawControl.common_close (client : RawControl (channel S W m) q B)
    (table : CommonTable C S false (rawActors q B)) :
    Residual.Close (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
        (B (clipped q z k)) z k)
      (unfilled S false (rawActors q B)) := by
  obtain ⟨u⟩ := raw_train b client
  exact client.pool_close b hk se out (Pool.generateSignals p C u (raw_bounded q B))
    (Pool.shared table.share)

include ph room small

theorem FlexClient.common_iff (client : FlexClient (channel S W m) W T)
    (table : CommonTable C S true (flexActors (fun _ ↦ T))) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (Family.cut q
      (Many.flexGap (Varying.positive q) S T (invalid m q)))) :=
  Ranking.flex_at_iff ph room small p (client.control.common_close b hk se table)

theorem FlexClient.secure_of_common (client : FlexClient (channel S W m) W T)
    (table : CompleteTable C S true (flexActors (fun _ ↦ T))) :
    FlexSecure hh S T := by
  have lim := flex_bounded (fun _ ↦ T)
  have zero := unfilled_zero lim (table.filled lim)
  apply (client.common_iff b hk se ph room small table.common).mpr
  exact zero

include out

theorem RawClient.common_iff (client : RawClient (channel S W m) q D)
    (table : CommonTable C S false (rawActors q (fun _ ↦ D))) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (Family.cut q
      (Many.rawGap (Varying.positive q) S D q (invalid m q)))) :=
  Ranking.raw_at_iff ph room small p (client.control.common_close b hk se out table)

theorem RawClient.secure_of_common (client : RawClient (channel S W m) q D)
    (table : CompleteTable C S false (rawActors q (fun _ ↦ D))) :
    RawSecure hh S D q := by
  have lim := raw_bounded q (fun _ ↦ D)
  have zero := unfilled_zero lim (table.filled lim)
  apply (client.common_iff b hk se out ph room small table.common).mpr
  exact zero

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
