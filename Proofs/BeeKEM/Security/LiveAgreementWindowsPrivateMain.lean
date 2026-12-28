module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivateRate
public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivateSecure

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

namespace PrivateCircle

open Phase.Private (rawGame rawActor flexGame flexActor protocol)
open Sampling.Circle (width queries fees)
open Growing.All (People)
open Lottery.AddressSampler (rank encode_value)

variable {n t d : Nat → Nat}

open Oracle
open Sampling.Circle (poly poly_fees poly_seats)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {unit : Nat → Nat} (S : Sampling.Setup P (width n))
    (pm : PolyBound m) (pt : PolyBound t) (pd : PolyBound d)

local notation "M" => Sampling.Circle.seats m
local notation "Q" => queries m t d
local notation "H" => Varying.height Q
local notation "hh" => Varying.positive Q
local notation "XR" => (direct (plain P n m t d r))
local notation "XT" => (tagged (withTags P n m t d r))
local notation "pq" => (Sampling.Circle.poly pm pt pd)
local notation "D" => Polar.Stagger.Roster.schedule Q
local notation "bank" => Sampling.Home.directory (width n) (poly_seats pm) pq
local notation "room" => (fun _ ↦ Nat.lt_succ_self _)

def rawTests (r unit : Nat → Nat) :=
  Phase.Private.raw D hh S room (direct (plain P n m t d r)) bank unit

def flexTests (r unit : Nat → Nat) :=
  Phase.Private.flex D hh S room (tagged (withTags P n m t d r)) bank unit

variable (pr : PolyBound r) (pu : PolyBound unit) (ok : S.Fast) (correct : Negligible S.error)

include pm pt pd pr pu ok correct

theorem raw_secure
    (hk : RandomBits.Unary.HKR S.S S.T Q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (rawTests S pm pt pd r unit))))
    (se : RandomBits.Unary.CPA S.S S.T Q (Atomic.length P (width n))
      (RandomBits.Original.encryptionClass S.T (rawTests S pm pt pd r unit)))
    (out : RandomBits.Unary.Root S.S S.T Q S.e
      (RandomBits.Original.publicClass S.T (rawTests S pm pt pd r unit))) :
    Phase.Private.RawSecure hh S XR Q ∧ S.Operational M Q H hh ∧
      Curve t (rawRate S hh m t d r) := by
  have live := S.functional ok (poly_seats pm) pq correct (S.tested hk)
  have safe := Rotation.raw_main S hh room (plain P n m t d r) ok (poly_seats pm)
    pq (Varying.poly_height pq) pr pu (poly_fees pm pt pd) correct hk se out (paid P n m t d r)
  exact ⟨safe,live,raw_curve S hh m t d r live safe⟩

theorem flex_secure
    (hk : RandomBits.Unary.HKR S.S S.T Q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flexTests S pm pt pd r unit))))
    (se : RandomBits.Unary.CPA S.S S.T Q (Atomic.length P (width n))
      (RandomBits.Tagged.encryptionClass S.T (flexTests S pm pt pd r unit))) :
    Phase.Private.FlexSecure hh S XT ∧ S.Operational M Q H hh ∧
      Curve t (flexRate S hh m t d r) := by
  have live := S.functional ok (poly_seats pm) pq correct (S.tested hk)
  have safe := Rotation.flex_main S hh room (withTags P n m t d r) ok (poly_seats pm)
    pq (Varying.poly_height pq) pr pu (poly_fees pm pt pd) correct hk se (paid_tags P n m t d r)
  exact ⟨safe,live,flex_curve S hh m t d r live safe⟩

end PrivateCircle

end Observe.Windows.Rotation

end Proofs.BeeKEM.Security.Live.Agreement
