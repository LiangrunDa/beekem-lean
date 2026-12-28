module

public import Proofs.BeeKEM.Security.VisibleRouteHidden
public import Proofs.BeeKEM.Security.VisibleRouteNine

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
theorem remaining_hard (d₀ : 3 ≤ d) :
    Transfer.Output.Sub (filtered (remaining m q d)) (hard m q d) := by
  refine ⟨0,?_⟩
  intro z k _ _ _ i t run hit yes
  exact ⟨yes,fun low ↦ low.safe run hit yes.2 d₀ yes.1.2⟩

include pm pq room ok ph small

section

variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_all (d₀ : 3 ≤ d) :
    FlexAll hh S m q ↔
      (∀ b : ∀ z, User (m z), FlexSteps hh S (blind q b)) ∧
      (∀ b : ∀ z, User (m z), FlexSteps hh S (hidden (remaining m q d) b)) ∧
      Transfer.FlexTarget hh S (hard m q d) := by
  constructor
  · intro all
    have pass := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ flex_needed pq pass,fun _ ↦ flex_needed pq pass,Transfer.flex_necessary pass⟩
  rintro ⟨coldSteps,restSteps,test⟩
  have base := flex_base pm pq room ok sec d₀ test
  apply (FrontierBound.flex_targets pm pq room ok ph small sec d₀).mpr
  refine ⟨fun b ↦ flex_of_steps pm pq base (coldSteps b),?_⟩
  exact flex_split pm pq (fun b ↦ flex_of_steps pm pq base (restSteps b))
    ((remaining_hard d₀).flex pq test)

end

section

variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_all (d₀ : 3 ≤ d) :
    RawAll hh S m q ↔
      (∀ b : ∀ z, User (m z), RawSteps hh S (blind q b)) ∧
      (∀ b : ∀ z, User (m z), RawSteps hh S (hidden (remaining m q d) b)) ∧
      Transfer.RawTarget hh S (hard m q d) := by
  constructor
  · intro all
    have pass := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ raw_needed pq pass,fun _ ↦ raw_needed pq pass,Transfer.raw_necessary pass⟩
  rintro ⟨coldSteps,restSteps,test⟩
  have base := raw_base pm pq room ok sec out d₀ test
  apply (FrontierBound.raw_targets pm pq room ok ph small sec out d₀).mpr
  refine ⟨fun b ↦ raw_of_steps pm pq base (coldSteps b),?_⟩
  exact raw_split pm pq (fun b ↦ raw_of_steps pm pq base (restSteps b))
    ((remaining_hard d₀).raw pq test)

end

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
