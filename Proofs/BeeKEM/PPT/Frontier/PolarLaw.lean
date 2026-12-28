module

public import Proofs.BeeKEM.PPT.Frontier.PolarCharge

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Polar

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors)
open scoped ENNReal

variable {I J : Flags r}

open Levels.Family (cut)
open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)
open Moving (available slices)
open Training (actual)
open Select.Meter (Actor)
open Online.Adaptive (axisRate)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem covered_mean (S : Setup P bits) (X : Training.Players P bits m q r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (E : Transcript (User (m z)) → Prop) (b : Bool) :
    Screen.slice (generate _ _ _ (pos z) (S.K z) (S.e z))
      (transform S m q z) (fun x ↦ X z k a (Derived.tags x)) k (draws (S.S z) _ _ _) i.val b -
      Groups.publicMiss (pos z) (S.K z) (S.e z) (transform S m q z) k (X z k a) i (S.S z) E b =
    mean fun j : Draws S m q z ↦ let u := actual S true X z k a i b j
      if Screen.Accept k i.val u ∧ E u then (1 : ℝ) else 0 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let V := fun t : Transcript (User (m z)) ↦ Screen.Accept k i.val t ∧ E t
  let A := X z k a
  let F := transform S m q z
  refine (Notice.subtract_missed (pos z) k i (S.K z) (S.e z) F A (S.S z)
    (fun _ ↦ E) b).trans ?_
  refine ((Training.event_law (pos z) (S.K z) (S.e z) F k A (S.pad z) i (S.S z) b V).trans
    (Training.side_mean S m q z (fun s ↦ V (Training.observed (pos z) (S.K z) (S.e z) F k A
      (S.pad z) i b s)))).trans ?_
  apply congrArg mean
  funext j
  simp only [V,A,F,Training.actual,Training.mode,Notice.transform,↓reduceIte]
  split <;> rfl

theorem covered (S : Setup P bits) (X : Training.Players P bits m q r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (E : Transcript (User (m z)) → Prop) :
    diff (Screen.slice (generate _ _ _ (pos z) (S.K z) (S.e z))
      (transform S m q z) (fun x ↦ X z k a (Derived.tags x)) k (draws (S.S z) _ _ _) i.val) -
      diff (Groups.publicMiss (pos z) (S.K z) (S.e z) (transform S m q z) k (X z k a) i (S.S z) E) =
    diff fun b ↦ mean fun j : Draws S m q z ↦ let u := actual S true X z k a i b j
      if Screen.Accept k i.val u ∧ E u then (1 : ℝ) else 0 := by
  rw [diff,diff,diff,sub_sub_sub_comm]
  exact congrArg₂ (· - ·) (covered_mean S X z k a i E true) (covered_mean S X z k a i E false)

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
