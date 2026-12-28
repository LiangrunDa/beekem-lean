module

public import Proofs.BeeKEM.PPT.Frontier.PilotTarget
public import Proofs.BeeKEM.PPT.Frontier.PilotLaw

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

namespace Pilot

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Sampler.Bucket (half)
open Training (label draw)
open Lottery.Retry (mean)
open Phase.Private (count)

open Adaptive (Listing axisRate)
open Notice (transform)
open Family (cut)
open RandomBits (clipped clipped_pos clipped_le)
open Records.Digits (full)
open Residual (Amount magnitude)
open scoped ENNReal

open Classical

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem total_side (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) :
    axisRate (pos z) (S.K z) (S.e z) (transform S m q z) k (flexPlayer T a.val z) i (S.S z)
      (fun x t ↦ Function.Injective (Wide.table x) ∧ Screen.Accept k i.val t ∧
        Cuts.Full (pos z) k i t) b =
    mean fun j : Draws S m q z ↦
      if Good S T z k a i b (side S m q z j) then (1 : ℝ) else 0 := by
  rw [axis_mean]
  apply congrArg mean
  funext j
  have val := Training.side_valid S m q z j
  have same : Wide.table (Levels.adjust (Training.blank (m z) (q z)) (side S m q z j).1.1.1) =
      Wide.table (side S m q z j).1.1.1 := rfl
  simp only [Good,val,true_and,same,view]

theorem total_near (p : Inputs S W m q r) (hk : HKR S W)
    (T : Phase.Private.Tagged P bits m q σ r) :
    Residual.Close (cut q (Moving.slices S (transform S m q) (fun z _ a ↦ flexPlayer T a.val z)
      (full m q r))) (cut q (total S T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  refine ((low.add low).mul_poly (pq.add (PolyBound.const 1))).mono fun z k _ ↦ ?_
  apply Records.mean_bound (Phase.Private.positive r z)
  intro a i
  let j := clipped q z k
  let K := S.K z
  let e := S.e z
  let A := flexPlayer T a.val z
  let F := transform S m q z
  let μ := S.S z
  let C := full m q r z j a i
  let E := fun (_ : Draw (P z) (m z) (q z) (H z)) (t : Transcript (User (m z))) ↦
    Screen.Accept j i.val t ∧ C t
  let Y := fun (x : Draw (P z) (m z) (q z) (H z)) t ↦ Function.Injective (Wide.table x) ∧ E x t
  have eq : diff (Screen.slice (generate _ _ _ (pos z) K e) F (fun x ↦ A (Derived.tags x))
      j (draws μ _ _ _) i.val) - diff (Groups.publicMiss (pos z) K e F j A i μ C) =
      diff (axisRate (pos z) K e F j A i μ E) := by
    have sub := Notice.subtract_missed (pos z) j i K e F A μ (fun _ ↦ C)
    rw [diff,diff,diff,sub_sub_sub_comm]
    exact congrArg₂ (· - ·) (sub true) (sub false)
  have rate := Listing.rate_error (pos z) j i K e F A μ E Y
    (fun _ _ inj ↦ (and_iff_right inj).symm)
  have wr : axisRate (pos z) K e F j A i μ Y = fun b ↦
      mean fun w : Draws S m q z ↦
        if Good S T z j a i b (side S m q z w) then (1 : ℝ) else 0 :=
    funext (total_side S T z j a i)
  rw [← eq,wr] at rate
  exact rate

theorem full_close (p : Inputs S W m q r) (hk : HKR S W)
    (ok : UniformSmall (magnitude (cut q (total S T)))) :
    Residual.Close (totalFlex pos S T) (After.missed S T (full m q r)) := by
  have small := (total_near p hk T).transfer ok
  let X := fun (z _ : Nat) (a : Fin (count r z)) ↦ flexPlayer T a.val z
  have eq : (fun z k ↦ cut q (Moving.overall S (transform S m q) X) z k -
      cut q (Moving.excluded S (transform S m q) X (full m q r)) z k) =
      cut q (Moving.slices S (transform S m q) X (full m q r)) :=
    funext fun z ↦ funext fun k ↦ Moving.total_diff S _ X
      (fun j _ a ↦ Select.Meter.Actor.tagged_limit (Phase.Private.fix T a.val) j) _ _ _
  rw [show cut q (Moving.overall S (transform S m q) X) = totalFlex pos S T from
    Moving.flex_total S (fun _ ↦ T)] at eq
  exact Eq.mpr (congrArg (fun x ↦ UniformSmall (magnitude x)) eq) small

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
