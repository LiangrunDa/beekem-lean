module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivate
public import Proofs.BeeKEM.Security.PhasePrivateSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Rotation

open IdealSecret SingleChallenge Wide Wide.Select MeasureTheory
open Phase.Private (Original Tagged)
open Phase.Learning
open Phase.Learning.BatchFit.Prune
open Polar.Stagger (Dispatch States)
open Wide.Select.Meter (Actor)
open Cost (Tick)

variable {P : Nat → Suite} {bits m q r h u : Nat → Nat}

open Oracle
open Phase.Private (raw flex)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {unit : Nat → Nat} (S : Sampling.Setup P bits) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (A : Raw P bits m r) (T : Flex P bits m q r)
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (work : PolyBound u) (correct : Negligible S.error)

local notation "bank" => Sampling.Home.directory bits pm pq
local notation "D" => Polar.Stagger.Roster.schedule q
local notation "time" => (Phase.Grouped.Meter.whole_timely q)
local notation "fixed" => (training (h := h) (P := P) (bits := bits) pm pq)

include ok pm pq ph pr pu work correct

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw D hh S room (direct A) bank unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw D hh S room (direct A) bank unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw D hh S room (direct A) bank unit)))
    (active : Paid q u A) :
    Phase.Private.RawSecure hh S (direct A) q :=
  Phase.Private.raw_secure (U := bank) D hh S room (direct A) ok pm pq ph (PolyBound.const 1)
    pr pu time fixed correct hk se out (direct_fast pq work active) (raw_scope S hh pm pq A)

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex D hh S room (tagged T) bank unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex D hh S room (tagged T) bank unit)))
    (active : PaidTags u T) :
    Phase.Private.FlexSecure hh S (tagged T) :=
  Phase.Private.flex_secure (U := bank) D hh S room (tagged T) ok pm pq ph (PolyBound.const 1)
    pr pu time fixed correct hk se (tagged_fast pq work active) (flex_scope S hh pm pq T)

end Observe.Windows.Rotation

end Proofs.BeeKEM.Security.Live.Agreement
