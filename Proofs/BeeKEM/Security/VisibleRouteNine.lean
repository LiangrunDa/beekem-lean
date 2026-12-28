module

public import Proofs.BeeKEM.Security.VisibleRouteSteps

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
include pm pq room ok

section

variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_base (d₀ : 3 ≤ d) (test : Transfer.FlexTarget hh S (hard m q d))
    (C : FlexCase P bits m q) :
    UniformSmall (flexKI S hh (VisibleRoute.flex C.player)) :=
  flex_reduce pm pq ok.bits
    (ByRequest.Static.flex_prices pm pq room ok (FrontierBound.poly pq d) sec)
    (ByRequest.Static.includes pm pq) ((hard_of d₀).flex pq test) C

include ph small in
theorem flex_nine_all (few : ∃ N, ∀ z, N ≤ z → q z ≤ 8) :
    FlexAll hh S m q ↔ ∀ b : ∀ z, User (m z), FlexSteps hh S (blind q b) := by
  constructor
  · exact fun all _ ↦ flex_needed pq ((Target.flex_all pm ok.bits pq ph room small).mp all)
  intro steps
  apply (FrontierBound.flex_nine_all pm pq room ok ph small sec few).mpr
  have hardTest : Transfer.FlexTarget hh S (hard m q 3) :=
    (hard_never 3 few).flex pq Transfer.Output.flex_never
  exact fun b ↦ flex_of_steps pm pq (flex_base pm pq room ok sec le_rfl hardTest) (steps b)

end

section

variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_base (d₀ : 3 ≤ d) (test : Transfer.RawTarget hh S (hard m q d))
    (C : RawCase P bits m q) :
    UniformSmall (rawKI S hh (VisibleRoute.raw C.player) q) :=
  raw_reduce pm pq ok.bits
    (ByRequest.Static.raw_prices pm pq room ok (FrontierBound.poly pq d) sec out)
    (ByRequest.Static.includes pm pq) ((hard_of d₀).raw pq test) C

include ph small in
theorem raw_nine_all (few : ∃ N, ∀ z, N ≤ z → q z ≤ 8) :
    RawAll hh S m q ↔ ∀ b : ∀ z, User (m z), RawSteps hh S (blind q b) := by
  constructor
  · exact fun all _ ↦ raw_needed pq ((Target.raw_all pm ok.bits pq ph room small).mp all)
  intro steps
  apply (FrontierBound.raw_nine_all pm pq room ok ph small sec out few).mpr
  have hardTest : Transfer.RawTarget hh S (hard m q 3) :=
    (hard_never 3 few).raw pq Transfer.Output.raw_never
  exact fun b ↦ raw_of_steps pm pq (raw_base pm pq room ok sec out le_rfl hardTest) (steps b)

end

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
