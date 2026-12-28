module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedSum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Extra

open Distinct (Values Rank)
open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pr : PolyBound r)

include pm pq ok pr

theorem flex_needed (all : Target.FlexTest hh S m q) (fast : FlexFast T) (c : Rank q) :
    Distinct.Single (flexValue hh S c T) q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  apply Distinct.single_of_all
  intro w a cap
  have bound := (all.all pm ok.bits pq pr (tagged S.fill c w a T)
    (flex_fast pq fast S.fill c w a cap)).schedule w.win w.pos
  rw [Phase.Private.flex_eq] at bound
  simpa only [magnitude,flex_value] using bound

theorem raw_needed (all : Target.RawTest hh S m q) (fast : RawFast q A) (c : Rank q) :
    Distinct.Single (rawValue hh S c A) q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  apply Distinct.single_of_all
  intro w a cap
  have bound := (all.all pm ok.bits pq pr (original S.fill c w a A)
    (raw_fast pq fast S.fill c w a cap)).schedule w.win w.pos
  rw [Phase.Private.raw_eq] at bound
  simpa only [magnitude,raw_value] using bound

include room

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (flexWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
include secure

theorem flex_ki (fast : FlexFast T) (c : Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (each : Distinct.Single (flexValue hh S c T) q) : UniformSmall (flexKI S hh T) := by
  apply (Stored.flex_iff pm pq room ok pr secure fast c before).mpr
  simpa only [flex_last,flex_first] using Distinct.Single.close pq each

include ph small in
theorem flex_secure (fast : FlexFast T) {d : Target.Selectors m q}
    (before : Target.FlexBefore d T) (each : Each q (flexSignal hh S d T)) :
    FlexSecure hh S T :=
  flex_of_height hh hh S room room pm pq ph small T
    (flex_ki pm pq room ok pr secure fast (row d)
      (fun z i ids ↦ Narrow.ceiling (before z i ids))
      ((flex_each hh S d T before).mp each))

end

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (rawWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T (Stored.doubled q) S.e
      (walletRoot (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S A))
include secure extra

theorem raw_ki (fast : RawFast q A) (c : Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (each : Distinct.Single (rawValue hh S c A) q) : UniformSmall (rawKI S hh A q) := by
  apply (Stored.raw_iff pm pq room ok pr secure extra fast c before).mpr
  simpa only [raw_last,raw_first] using Distinct.Single.close pq each

include ph small in
theorem raw_secure (fast : RawFast q A) {d : Target.Selectors m q}
    (before : Target.RawBefore d A) (each : Each q (rawSignal hh S d A)) :
    RawSecure hh S A q :=
  raw_of_height hh hh S room room pm pq ph small A
    (raw_ki pm pq room ok pr secure extra fast (row d)
      (fun z i ↦ Narrow.ceiling (before z i))
      ((raw_each hh S d A before).mp each))

end

end Extra

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
