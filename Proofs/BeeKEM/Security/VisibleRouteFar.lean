module

public import Proofs.BeeKEM.Security.VisibleRouteSquareLow
public import Proofs.BeeKEM.Security.VisibleRouteFullScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Oracle
open Oracle.RandomBits (clipped)
open Phase.Private.Window
open Levels.Online
open Agreement
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

open Pinned (Schedule)
open ByRequest.Static
open scoped ENNReal

variable {u : Many.Test m q} (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem Late.of_all {F : Nat → Nat → Nat → ℝ}
    (low : ∀ a j : Nat → Nat, Negligible fun z ↦ ENNReal.ofReal |F z (a z) (j z)|) :
    Late F := by
  intro a j _ _
  refine ((low a (fun z ↦ j z+1)).add (low a j)).mono fun z ↦ ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub _ _)

def FlexFar (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (pm : PolyBound m) (pq : PolyBound q) (u : Many.Test m q) :=
  ∀ (C : FlexCase P bits m q) (w : Schedule q),
    Many.Isolated.FlexYes hh S w u C.player →
      Late (flexSquare hh S (Pinned.selectFlex pq w (fullCheck pm pq).test C).player w)

include pq in
theorem flex_late (all : Target.FlexTest hh S m q) (C : FlexCase P bits m q) (w : Schedule q) :
    Late (flexSquare hh S C.player w) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Late.of_all
  intro a j
  let v := squares m pq w a j
  have low := (all C.d _
    (Disclosure.flex_fast pq (PublicKeys.flex_fast pq C.fast S.fill w) v w.win)
    (Disclosure.flex_before (PublicKeys.flex_before C.before S.fill w) v w.win)).schedule
      w.win w.pos
  simpa only [Phase.Private.flex_eq,magnitude,Disclosure.flex_curve,PublicKeys.flex_value,
    v,squares,flexSquare] using low

theorem flex_far (all : Target.FlexTest hh S m q) : FlexFar hh S pm pq u :=
  fun C w _ ↦ flex_late pq all (Pinned.selectFlex pq w (fullCheck pm pq).test C) w

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec
include room ok

theorem FlexFar.target (full : FullTest u) (test : FlexFar hh S pm pq u) :
    Transfer.FlexTarget hh S u := by
  intro C w yes
  have low := flex_square (hh := hh) pm pq room ok (PolyBound.const 0) w sec
    C.fast (test C w yes)
  change Negligible (fun z ↦ ENNReal.ofReal
    |totalFlex hh S (Pinned.selectFlex pq w (fullCheck pm pq).test C).player z (w.win z)|) at low
  simpa only [magnitude,flex_full_score pm pq full C w yes] using low

end

def RawFar (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (pm : PolyBound m) (pq : PolyBound q) (u : Many.Test m q) :=
  ∀ (C : RawCase P bits m q) (w : Schedule q),
    Many.Isolated.RawYes hh S w u C.player →
      Late (rawSquare hh S q (Pinned.selectRaw pq w (fullCheck pm pq).test C).player w)

include pq in
theorem raw_late (all : Target.RawTest hh S m q) (C : RawCase P bits m q) (w : Schedule q) :
    Late (rawSquare hh S q C.player w) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Late.of_all
  intro a j
  let v := squares m pq w a j
  have low := (all C.d _
    (Disclosure.raw_fast pq (PublicKeys.raw_fast pq C.fast S.fill w) v w.win)
    (Disclosure.raw_before (PublicKeys.raw_before C.before S.fill w) v w.win)).schedule
      w.win w.pos
  simpa only [Phase.Private.raw_eq,magnitude,Disclosure.raw_curve,PublicKeys.raw_value,
    v,squares,rawSquare] using low

theorem raw_far (all : Target.RawTest hh S m q) : RawFar hh S pm pq u :=
  fun C w _ ↦ raw_late pq all (Pinned.selectRaw pq w (fullCheck pm pq).test C) w

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out
include room ok

theorem RawFar.target (full : FullTest u) (test : RawFar hh S pm pq u) :
    Transfer.RawTarget hh S u := by
  intro C w yes
  have low := raw_square (hh := hh) pm pq room ok (PolyBound.const 0) w sec out
    C.fast (test C w yes)
  change Negligible (fun z ↦ ENNReal.ofReal
    |totalRaw m q h hh S (Pinned.selectRaw pq w (fullCheck pm pq).test C).player z (w.win z)|) at low
  simpa only [magnitude,raw_full_score pm pq full C w yes] using low

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
