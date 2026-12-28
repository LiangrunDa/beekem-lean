module

public import Proofs.BeeKEM.Security.VisibleRouteFar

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

theorem steep_full (J : Shape.Curve m q) (R : Nat → Nat) : FullTest (steep J R) :=
  fun _ _ _ _ yes ↦ yes.1.1.2.1

private theorem erase_filter (u : Many.Test m q) : Sub (filtered u) u :=
  ⟨0,fun {_ _} _ _ _ {_ _} _ _ yes ↦ yes.1⟩

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec
include pm pq room ok

include ph small in
theorem flex_frontier :
    FlexAll hh S m q ↔ FlexLocal hh S fill (conflict m q) ∧
      ∀ J : Shape.Curve m q, Shape.High J → ∀ R : Nat → Nat, Growing R →
        FlexFar hh S pm pq (steep J R) := by
  constructor
  · intro all
    have pass := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨flex_local pm pq ok fill pass,fun _ _ _ _ ↦ flex_far pm pq pass⟩
  rintro ⟨low,huge⟩
  have left := low.pair pm pq room ok fill sec
  have right (J : Shape.Curve m q) (high : Shape.High J) :
      Transfer.FlexTarget hh S (Shape.witness J) := by
    obtain ⟨R,grow,sub⟩ := steep_sub pq high
    exact sub.flex pq ((huge J high R grow).target pm pq room ok sec (steep_full J R))
  have base := Guard.flex_base pm pq room ok sec ((filtered_sub conflict_sub).flex pq left.2)
    (fun J high ↦ (erase_filter (Shape.witness J)).flex pq (right J high))
  apply (Shape.flex_all pm pq room ok ph small sec).mpr
  exact ⟨conflict_sub.flex pq (left.target pm pq fill base),right⟩

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out
include pm pq room ok

include ph small in
theorem raw_frontier :
    RawAll hh S m q ↔ RawLocal hh S fill (conflict m q) ∧
      ∀ J : Shape.Curve m q, Shape.High J → ∀ R : Nat → Nat, Growing R →
        RawFar hh S pm pq (steep J R) := by
  constructor
  · intro all
    have pass := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨raw_local pm pq ok fill pass,fun _ _ _ _ ↦ raw_far pm pq pass⟩
  rintro ⟨low,huge⟩
  have left := low.pair pm pq room ok fill sec out
  have right (J : Shape.Curve m q) (high : Shape.High J) :
      Transfer.RawTarget hh S (Shape.witness J) := by
    obtain ⟨R,grow,sub⟩ := steep_sub pq high
    exact sub.raw pq ((huge J high R grow).target pm pq room ok sec out (steep_full J R))
  have base := Guard.raw_base pm pq room ok sec out ((filtered_sub conflict_sub).raw pq left.2)
    (fun J high ↦ (erase_filter (Shape.witness J)).raw pq (right J high))
  apply (Shape.raw_all pm pq room ok ph small sec out).mpr
  exact ⟨conflict_sub.raw pq (left.target pm pq fill base),right⟩

end

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
