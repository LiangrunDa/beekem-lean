module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedSecure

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

include pm pq room ok

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (flexWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
include secure

theorem flex_test :
    Target.FlexTest hh S m q ↔
      ∀ T : FlexCase P bits m q, Each q (flexSignal hh S T.d T.player) := by
  constructor
  · intro all T
    exact (flex_each hh S T.d T.player T.before).mpr
      (flex_needed pm pq ok (PolyBound.const 0) all T.fast _)
  intro each d σ B fast before
  exact flex_ki pm pq room ok (PolyBound.const 0) secure fast (row d)
    (fun z i ids ↦ Narrow.ceiling (before z i ids))
    ((flex_each hh S d B before).mp (each ⟨σ,d,B,fast,before⟩))

theorem flex_arbitrary :
    Target.FlexTest hh S m q ↔ ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T → ∀ c : Rank q,
        Distinct.Single (flexValue hh S c T) q := by
  refine ⟨fun all {_} pr {_} _ fast ↦ flex_needed pm pq ok pr all fast,fun each ↦ ?_⟩
  apply (flex_test pm pq room ok secure).mpr
  intro T
  exact (flex_each hh S T.d T.player T.before).mpr (each (PolyBound.const 0) _ T.fast _)

include ph small in
theorem flex_all :
    FlexAll hh S m q ↔
      ∀ T : FlexCase P bits m q, Each q (flexSignal hh S T.d T.player) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test pm pq room ok secure)

include ph small in
theorem flex_variation :
    FlexAll hh S m q ↔
      ∀ T : FlexCase P bits m q, WindowSmall q (mass T.d (flexSignal hh S T.d T.player)) := by
  apply (flex_all pm pq ph room ok small secure).trans
  apply forall_congr'
  intro T
  rw [flex_mass hh S T.d T.player T.before,flex_each hh S T.d T.player T.before]
  exact Distinct.variation_iff pq

end

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (rawWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T (Stored.doubled q) S.e
      (walletRoot (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S A))
include secure extra

theorem raw_test :
    Target.RawTest hh S m q ↔
      ∀ A : RawCase P bits m q, Each q (rawSignal hh S A.d A.player) := by
  constructor
  · intro all A
    exact (raw_each hh S A.d A.player A.before).mpr
      (raw_needed pm pq ok (PolyBound.const 0) all A.fast _)
  intro each d σ B fast before
  exact raw_ki pm pq room ok (PolyBound.const 0) secure extra fast (row d)
    (fun z i ↦ Narrow.ceiling (before z i))
    ((raw_each hh S d B before).mp (each ⟨σ,d,B,fast,before⟩))

theorem raw_arbitrary :
    Target.RawTest hh S m q ↔ ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A → ∀ c : Rank q,
        Distinct.Single (rawValue hh S c A) q := by
  refine ⟨fun all {_} pr {_} _ fast ↦ raw_needed pm pq ok pr all fast,fun each ↦ ?_⟩
  apply (raw_test pm pq room ok secure extra).mpr
  intro A
  exact (raw_each hh S A.d A.player A.before).mpr (each (PolyBound.const 0) _ A.fast _)

include ph small in
theorem raw_all :
    RawAll hh S m q ↔
      ∀ A : RawCase P bits m q, Each q (rawSignal hh S A.d A.player) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test pm pq room ok secure extra)

include ph small in
theorem raw_variation :
    RawAll hh S m q ↔
      ∀ A : RawCase P bits m q, WindowSmall q (mass A.d (rawSignal hh S A.d A.player)) := by
  apply (raw_all pm pq ph room ok small secure extra).trans
  apply forall_congr'
  intro A
  rw [raw_mass hh S A.d A.player A.before,raw_each hh S A.d A.player A.before]
  exact Distinct.variation_iff pq

end

end Extra

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
