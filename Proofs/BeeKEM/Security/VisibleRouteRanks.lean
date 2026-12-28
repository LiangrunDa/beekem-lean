module

public import Proofs.BeeKEM.Security.VisibleRouteQuiet
public import Proofs.BeeKEM.Security.VisibleRouteGuardAll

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

open VisibleRoute.Prefix (chain combine)

def ranks (q : Nat → Nat) (w : Schedule q) (F : Distinct.Values) : Prop :=
  ∀ j : Distinct.Rank q, Negligible fun z ↦ ENNReal.ofReal |Distinct.step F z (w.win z) (j z).val|

theorem ranks.ends {w : Schedule q} {F : Distinct.Values} (steps : ranks q w F) (pq : PolyBound q) :
    Negligible fun z ↦ ENNReal.ofReal |F z (w.win z) (q z+1) - F z (w.win z) 0| :=
  chain (f := fun z ↦ F z (w.win z)) (pq.add (PolyBound.const 1)) (fun _ ↦ Nat.succ_pos _) steps

def FlexRanks (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) :=
  ∀ (C : FlexCase P bits m q) (w : Schedule q), Many.Isolated.FlexYes hh S w u C.player →
    ranks q w (Distinct.flexValue hh S C.player)

include pm pq ok in
theorem flex_ranks (all : Target.FlexTest hh S m q) : FlexRanks hh S u :=
  fun C w _ ↦ Distinct.flex_needed pm pq ok (PolyBound.const 0) all C.fast w

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec
include pm pq room ok

theorem FlexRanks.target (test : FlexRanks hh S u) : Transfer.FlexTarget hh S u := by
  intro C w yes
  have near := (test C w yes).ends pq
  simp only [Distinct.flex_first,Distinct.flex_last] at near
  have low := flex_quiet (hh := hh) pm pq room ok (PolyBound.const 0) sec w C.fast
  apply (combine near low).mono
  intro z
  rw [magnitude,yes.rate]

end

def RawRanks (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) :=
  ∀ (C : RawCase P bits m q) (w : Schedule q), Many.Isolated.RawYes hh S w u C.player →
    ranks q w (Distinct.rawValue hh S q C.player)

include pm pq ok in
theorem raw_ranks (all : Target.RawTest hh S m q) : RawRanks hh S u :=
  fun C w _ ↦ Distinct.raw_needed pm pq ok (PolyBound.const 0) all C.fast w

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out
include pm pq room ok

theorem RawRanks.target (test : RawRanks hh S u) : Transfer.RawTarget hh S u := by
  intro C w yes
  have near := (test C w yes).ends pq
  simp only [Distinct.raw_first,Distinct.raw_last] at near
  have low := raw_quiet (hh := hh) pm pq room ok (PolyBound.const 0) sec out w C.fast
  apply (combine near low).mono
  intro z
  rw [magnitude,yes.rate]

end

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
