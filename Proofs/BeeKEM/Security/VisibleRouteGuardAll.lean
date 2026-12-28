module

public import Proofs.BeeKEM.Security.VisibleRouteGuardPass
public import Proofs.BeeKEM.Security.VisibleRouteKeyAll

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

open ByRequest.Static
variable (fill : ∀ z, (P z).SK)

def FlexPair (hh : ∀ z, 0 < h z) (S : Setup P bits) (fill : ∀ z, (P z).SK)
    (u : Many.Test m q) :=
  (∀ b : ∀ z, User (m z), FlexKeys hh S fill (hidden u b)) ∧
    Transfer.FlexTarget hh S (filtered u)

include pq in
theorem flex_pair (all : Target.FlexTest hh S m q) : FlexPair hh S fill u :=
  ⟨fun _ ↦ flex_keys pq all,Transfer.flex_necessary all⟩

include pm pq in
theorem FlexPair.target
    (base : ∀ C : FlexCase P bits m q, UniformSmall (flexKI S hh (VisibleRoute.flex C.player)))
    (test : FlexPair hh S fill u) : Transfer.FlexTarget hh S u :=
  flex_split pm pq (fun b ↦ flex_of_keys pm pq base (test.1 b)) test.2

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include pm pq room ok ph small sec

theorem flex_curves :
    FlexAll hh S m q ↔ FlexPair hh S fill (CountTests.denied m q) ∧
      ∀ J : Shape.Curve m q, Shape.High J → FlexPair hh S fill (Shape.witness J) := by
  constructor
  · intro all
    have pass := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨flex_pair pq fill pass,fun _ _ ↦ flex_pair pq fill pass⟩
  rintro ⟨denied,tests⟩
  have base := Guard.flex_base pm pq room ok sec denied.2 (fun J hj ↦ (tests J hj).2)
  apply (Shape.flex_all pm pq room ok ph small sec).mpr
  exact ⟨denied.target pm pq fill base,fun J hj ↦ (tests J hj).target pm pq fill base⟩

end

def RawPair (hh : ∀ z, 0 < h z) (S : Setup P bits) (fill : ∀ z, (P z).SK)
    (u : Many.Test m q) :=
  (∀ b : ∀ z, User (m z), RawKeys hh S fill (hidden u b)) ∧
    Transfer.RawTarget hh S (filtered u)

include pq in
theorem raw_pair (all : Target.RawTest hh S m q) : RawPair hh S fill u :=
  ⟨fun _ ↦ raw_keys pq all,Transfer.raw_necessary all⟩

include pm pq in
theorem RawPair.target
    (base : ∀ C : RawCase P bits m q, UniformSmall (rawKI S hh (VisibleRoute.raw C.player) q))
    (test : RawPair hh S fill u) : Transfer.RawTarget hh S u :=
  raw_split pm pq (fun b ↦ raw_of_keys pm pq base (test.1 b)) test.2

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include pm pq room ok ph small sec out

theorem raw_curves :
    RawAll hh S m q ↔ RawPair hh S fill (CountTests.denied m q) ∧
      ∀ J : Shape.Curve m q, Shape.High J → RawPair hh S fill (Shape.witness J) := by
  constructor
  · intro all
    have pass := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨raw_pair pq fill pass,fun _ _ ↦ raw_pair pq fill pass⟩
  rintro ⟨denied,tests⟩
  have base := Guard.raw_base pm pq room ok sec out denied.2 (fun J hj ↦ (tests J hj).2)
  apply (Shape.raw_all pm pq room ok ph small sec out).mpr
  exact ⟨denied.target pm pq fill base,fun J hj ↦ (tests J hj).target pm pq fill base⟩

end

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
