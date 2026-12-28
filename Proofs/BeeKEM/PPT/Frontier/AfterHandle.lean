module

public import Proofs.BeeKEM.PPT.Frontier.AfterUnit

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace After

open Levels
open Porch (breadth Visited codeMask)

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Notice (transform)
open Levels.Family (cut)
open RandomBits (clipped clipped_le clipped_pos)
open Phase.Private (flexPlayer totalFlex)
open Lottery.Retry (mean)

variable {Y : Porch.Survey P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)} {C : Records.Criteria m q r}

def Handles (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (Y : Porch.Survey P m q r s) (G : Moving.Plans m q L (Extra.width r s))
    (C : Records.Criteria m q r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) x y,
    let t := Groups.transcript (pos z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer T a.val z) x y
    let l := Porch.projected S Y z k a i (Derived.tags x) (Intake.initial x)
    Replay.RealLog (q z) (pos z) k t → Screen.Accept k i.val t →
      (C z k a i t ↔ (Notice.branch G z k a i l).covered (pos z) k i t)

def HandlesDistinct (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (Y : Porch.Survey P m q r s) (G : Moving.Plans m q L (Extra.width r s))
    (C : Records.Criteria m q r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) x y,
    let t := Groups.transcript (pos z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer T a.val z) x y
    let l := Porch.projected S Y z k a i (Derived.tags x) (Intake.initial x)
    Function.Injective (Wide.table x) → Replay.RealLog (q z) (pos z) k t → Screen.Accept k i.val t →
      (C z k a i t ↔ (Notice.branch G z k a i l).covered (pos z) k i t)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem compare_distinct (p : Inputs S W m q r) (hk : HKR S W)
    (sound : Moving.Sound G) (ok : HandlesDistinct S T Y G C) :
    Residual.Close (cut q (Moving.slices (r := r) S (transform S m q)
      (fun z _ a ↦ flexPlayer T a.val z) C))
      (cut q (Intake.earned S (Porch.projected S Y) G (fun _ ↦ T))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  refine ((low.add low).mul_poly (pq.add (PolyBound.const 1))).mono fun z k hp ↦ ?_
  apply Records.mean_bound (Phase.Private.positive r z)
  intro a i
  let j := clipped q z k
  have lo := clipped_pos q z hp
  have hi := clipped_le q z k
  exact unit_error_distinct (Porch.projected S Y z j a i) (pos z) j i (flexPlayer T a.val z) (S.S z)
    (Notice.branch G z j a i) (S.K z) (S.e z) (transform S m q z)
    (Select.Meter.Actor.tagged_limit (fix T a.val) z) (Nat.lt_succ_self _)
    (fun l ↦ (sound z j lo hi (Extra.join r s z (a,l)) i).1) (C z j a i) (ok z j lo hi a i)

theorem reduction_distinct (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (u : Porch.Efficient S W Y) (v : Moving.Printed G)
    (safe : Porch.Safe Y G) (sound : Moving.Sound G) (ok : HandlesDistinct S T Y G C) :
    Residual.Close (totalFlex pos S T) (cut q (Records.loss S (transform S m q)
      (fun z a ↦ flexPlayer T a.val z) C)) := by
  have build := Porch.built b u v safe client.control
  have tiny := Intake.earned_small p (Y := Porch.projected S Y) (U := fun _ ↦ T)
    (bounded v.count) sound (Intake.all_small p hk se
      (Varying.poly_height (bounded p.size.queries))
      (Intake.shares sound) (Intake.seals sound) build.1 (fun _ ↦ build.2))
  let X := fun (z _ : Nat) (a : Fin (Phase.Private.count r z)) ↦ flexPlayer T a.val z
  have eq : (fun z k ↦ cut q (Moving.overall S (transform S m q) X) z k -
      cut q (Moving.excluded S (transform S m q) X C) z k) =
      cut q (Moving.slices S (transform S m q) X C) :=
    funext fun z ↦ funext fun k ↦ Moving.total_diff S _ X
      (fun j _ a ↦ Select.Meter.Actor.tagged_limit (fix T a.val) j) C z (clipped q z k)
  rw [show cut q (Moving.overall S (transform S m q) X) = totalFlex pos S T from
    Moving.flex_total S (fun _ ↦ T)] at eq
  exact Eq.mpr (congrArg (fun x ↦ UniformSmall (Residual.magnitude x)) eq)
    ((compare_distinct p hk sound ok).transfer tiny)

theorem compare (p : Inputs S W m q r) (hk : HKR S W)
    (sound : Moving.Sound G) (ok : Handles S T Y G C) :
    Residual.Close (cut q (Moving.slices (r := r) S (transform S m q)
      (fun z _ a ↦ flexPlayer T a.val z) C))
      (cut q (Intake.earned S (Porch.projected S Y) G (fun _ ↦ T))) :=
  compare_distinct p hk sound (fun z k lo hi a i x y _ ↦ ok z k lo hi a i x y)

theorem reduction (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (u : Porch.Efficient S W Y) (v : Moving.Printed G)
    (safe : Porch.Safe Y G) (sound : Moving.Sound G) (ok : Handles S T Y G C) :
    Residual.Close (totalFlex pos S T) (cut q (Records.loss S (transform S m q)
      (fun z a ↦ flexPlayer T a.val z) C)) :=
  reduction_distinct b hk se client u v safe sound (fun z k lo hi a i x y _ ↦ ok z k lo hi a i x y)

end After

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
