module

public import Proofs.BeeKEM.Security.VisibleRouteKeySteps

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace Wallet

open FrontierBound
open Pinned (Schedule)
open Agreement

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {d : Nat}
    {u : Many.Test m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)

variable {reveal : Bool} (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)
    (ph : PolyBound h) (small : Negligible S.honestError)

variable (fill : ∀ z, (P z).SK)
include pm pq room ok ph small

section

variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_key_tests (d₀ : 3 ≤ d) :
    FlexAll hh S m q ↔
      (∀ b : ∀ z, User (m z), FlexKeys hh S fill
        (hidden (CountTests.residual m q (FrontierBound.budget q d)) b)) ∧
      Transfer.FlexTarget hh S (hard m q d) := by
  constructor
  · intro all
    have pass := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ flex_keys pq pass,Transfer.flex_necessary pass⟩
  rintro ⟨keys,test⟩
  have base := flex_base pm pq room ok sec d₀ test
  apply (ByRequest.Static.flex_target pm pq room ok ph small sec (FrontierBound.poly pq d)).mpr
  exact flex_split pm pq (fun b ↦ flex_of_keys pm pq base (keys b)) ((hard_of d₀).flex pq test)

theorem flex_nine_keys (few : ∃ N, ∀ z, N ≤ z → q z ≤ 8) :
    FlexAll hh S m q ↔ ∀ b : ∀ z, User (m z), FlexKeys hh S fill (blind q b) := by
  constructor
  · exact fun all _ ↦ flex_keys pq ((Target.flex_all pm ok.bits pq ph room small).mp all)
  intro keys
  apply (FrontierBound.flex_nine_all pm pq room ok ph small sec few).mpr
  have hardTest : Transfer.FlexTarget hh S (hard m q 3) :=
    (hard_never 3 few).flex pq Transfer.Output.flex_never
  exact fun b ↦ flex_of_keys pm pq (flex_base pm pq room ok sec le_rfl hardTest) (keys b)

end

section

variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_key_tests (d₀ : 3 ≤ d) :
    RawAll hh S m q ↔
      (∀ b : ∀ z, User (m z), RawKeys hh S fill
        (hidden (CountTests.residual m q (FrontierBound.budget q d)) b)) ∧
      Transfer.RawTarget hh S (hard m q d) := by
  constructor
  · intro all
    have pass := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ raw_keys pq pass,Transfer.raw_necessary pass⟩
  rintro ⟨keys,test⟩
  have base := raw_base pm pq room ok sec out d₀ test
  apply (ByRequest.Static.raw_target pm pq room ok ph small sec out (FrontierBound.poly pq d)).mpr
  exact raw_split pm pq (fun b ↦ raw_of_keys pm pq base (keys b)) ((hard_of d₀).raw pq test)

theorem raw_nine_keys (few : ∃ N, ∀ z, N ≤ z → q z ≤ 8) :
    RawAll hh S m q ↔ ∀ b : ∀ z, User (m z), RawKeys hh S fill (blind q b) := by
  constructor
  · exact fun all _ ↦ raw_keys pq ((Target.raw_all pm ok.bits pq ph room small).mp all)
  intro keys
  apply (FrontierBound.raw_nine_all pm pq room ok ph small sec out few).mpr
  have hardTest : Transfer.RawTarget hh S (hard m q 3) :=
    (hard_never 3 few).raw pq Transfer.Output.raw_never
  exact fun b ↦ raw_of_keys pm pq (raw_base pm pq room ok sec out le_rfl hardTest) (keys b)

end

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
