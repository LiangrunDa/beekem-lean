module

public import Proofs.BeeKEM.Security.VisibleRouteRanks
public import Proofs.BeeKEM.Security.FrontierThreshold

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

open Transfer.Output (Sub)

theorem filtered_sub {v : Many.Test m q} (smaller : Sub u v) : Sub (filtered u) (filtered v) := by
  obtain ⟨N,sub⟩ := smaller
  exact ⟨N,fun {_ _} ge pos cap {_ _} run hit yes ↦ ⟨sub ge pos cap run hit yes.1,yes.2⟩⟩

def FlexLocal (hh : ∀ z, 0 < h z) (S : Setup P bits) (fill : ∀ z, (P z).SK)
    (u : Many.Test m q) :=
  (∀ b : ∀ z, User (m z), FlexKeys hh S fill (hidden u b)) ∧
    FlexRanks hh S (filtered u)

include pm pq ok in
theorem flex_local (all : Target.FlexTest hh S m q) : FlexLocal hh S fill u :=
  ⟨fun _ ↦ flex_keys pq all,flex_ranks pm pq ok all⟩

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec
include pm pq room ok

theorem FlexLocal.pair (test : FlexLocal hh S fill u) : FlexPair hh S fill u :=
  ⟨test.1,test.2.target pm pq room ok sec⟩

include ph small in
theorem flex_tests :
    FlexAll hh S m q ↔ FlexLocal hh S fill (conflict m q) ∧
      ∀ J : Shape.Curve m q, Shape.High J → ∀ R : Nat → Nat, Growing R →
        FlexLocal hh S fill (steep J R) := by
  constructor
  · intro all
    have pass := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨flex_local pm pq ok fill pass,fun _ _ _ _ ↦ flex_local pm pq ok fill pass⟩
  rintro ⟨low,huge⟩
  have left := low.pair pm pq room ok fill sec
  have right (J : Shape.Curve m q) (high : Shape.High J) :
      ∃ R, Sub (Shape.witness J) (steep J R) ∧ FlexPair hh S fill (steep J R) := by
    obtain ⟨R,grow,sub⟩ := steep_sub pq high
    exact ⟨R,sub,(huge J high R grow).pair pm pq room ok fill sec⟩
  have base := Guard.flex_base pm pq room ok sec ((filtered_sub conflict_sub).flex pq left.2)
    (by
      intro J high
      obtain ⟨_,sub,test⟩ := right J high
      exact (filtered_sub sub).flex pq test.2)
  apply (Shape.flex_all pm pq room ok ph small sec).mpr
  refine ⟨conflict_sub.flex pq (left.target pm pq fill base),?_⟩
  intro J high
  obtain ⟨_,sub,test⟩ := right J high
  exact sub.flex pq (test.target pm pq fill base)

end

def RawLocal (hh : ∀ z, 0 < h z) (S : Setup P bits) (fill : ∀ z, (P z).SK)
    (u : Many.Test m q) :=
  (∀ b : ∀ z, User (m z), RawKeys hh S fill (hidden u b)) ∧
    RawRanks hh S (filtered u)

include pm pq ok in
theorem raw_local (all : Target.RawTest hh S m q) : RawLocal hh S fill u :=
  ⟨fun _ ↦ raw_keys pq all,raw_ranks pm pq ok all⟩

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out
include pm pq room ok

theorem RawLocal.pair (test : RawLocal hh S fill u) : RawPair hh S fill u :=
  ⟨test.1,test.2.target pm pq room ok sec out⟩

include ph small in
theorem raw_tests :
    RawAll hh S m q ↔ RawLocal hh S fill (conflict m q) ∧
      ∀ J : Shape.Curve m q, Shape.High J → ∀ R : Nat → Nat, Growing R →
        RawLocal hh S fill (steep J R) := by
  constructor
  · intro all
    have pass := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨raw_local pm pq ok fill pass,fun _ _ _ _ ↦ raw_local pm pq ok fill pass⟩
  rintro ⟨low,huge⟩
  have left := low.pair pm pq room ok fill sec out
  have right (J : Shape.Curve m q) (high : Shape.High J) :
      ∃ R, Sub (Shape.witness J) (steep J R) ∧ RawPair hh S fill (steep J R) := by
    obtain ⟨R,grow,sub⟩ := steep_sub pq high
    exact ⟨R,sub,(huge J high R grow).pair pm pq room ok fill sec out⟩
  have base := Guard.raw_base pm pq room ok sec out ((filtered_sub conflict_sub).raw pq left.2)
    (by
      intro J high
      obtain ⟨_,sub,test⟩ := right J high
      exact (filtered_sub sub).raw pq test.2)
  apply (Shape.raw_all pm pq room ok ph small sec out).mpr
  refine ⟨conflict_sub.raw pq (left.target pm pq fill base),?_⟩
  intro J high
  obtain ⟨_,sub,test⟩ := right J high
  exact sub.raw pq (test.target pm pq fill base)

end

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
