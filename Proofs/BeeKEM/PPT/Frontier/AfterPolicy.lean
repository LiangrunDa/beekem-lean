module

public import Proofs.BeeKEM.PPT.Frontier.AfterHandle
public import Proofs.BeeKEM.PPT.Frontier.AfterLift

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

variable {G : Moving.Plans m q L r} {C : Records.Criteria m q r} {g : Moving.Gate}

def Explains (g : Moving.Gate) (G : Moving.Plans m q L r) (C : Records.Criteria m q r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a i t,
    Replay.RealLog (q z) (pos z) k t → Screen.Accept k i.val t →
      (C z k a i t ↔ Moving.pass m q (Extra.width r (breadth m)) g z k
        (Extra.join r (breadth m) z (a,codeMask (free t))) i t ∧
        ∃ j, Covers (restrict (free t) (((G z k a i).policy j).atLog t)) (pos z) k i t)

theorem lift_safe (G : Moving.Plans m q L r) (T : Phase.Private.Tagged P bits m q σ r) :
    Porch.Safe (Porch.opening T) (lift G) := by
  intro z k a i ids pk sk sk' u j other
  simp only [Porch.opening,lift_initial,Bool.and_eq_true]
  intro on
  exact congrArg codeMask (Porch.walk_congr _ _ _ _ u other on.1)

theorem handles (ok : Explains g G C) (S : Setup P bits)
    (T : Phase.Private.Tagged P bits m q σ r) :
    Handles S T (Porch.opening T) (Moving.gated g (lift G)) C := by
  intro z k hp hi a i x y t l run hit
  let A := flexPlayer T a.val z
  let pk := Intake.initial x
  let sk := fun u ↦ (S.K z).sk (pk u)
  have mask : l = codeMask (free t) := by
    apply congrArg codeMask
    funext j
    have mem := Porch.walk_prefix (pos z) (S.K z) (S.e z) (transform S m q z) hp A x y j
    change Porch.walk pk sk (A (Derived.tags x) (.inl (.ready pk))) j = false ↔ Visited t j at mem
    have same := mem.trans (busy_iff t j).symm
    exact Bool.eq_iff_iff.mpr (by simpa only [← Bool.not_eq_false] using not_congr same)
  rw [mask]
  unfold Notice.branch
  rw [Moving.gated_iff _ _ _ _ _ _ t run hit, ok z k hp hi a i t run hit]
  refine and_congr_right fun _ ↦ exists_congr fun j ↦ ?_
  exact iff_of_eq (congrArg (fun M ↦ Covers M (pos z) k i t)
    (lift_at G z k a i (free t) j t).symm)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem opening_gate (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (v : Moving.Printed G) (fast : Moving.Gate.Fast g)
    (ok : Explains g G C) :
    Residual.Close (totalFlex pos S T) (cut q (Records.loss S (transform S m q)
      (fun z a ↦ flexPlayer T a.val z) C)) := by
  obtain ⟨u⟩ := Porch.efficient_opening p client
  let w := Notice.wider p ((Notice.defaultFast p u.width).prints p)
  exact reduction b hk se client u (Moving.gated_print w fast (lift_print p v))
    (lift_safe G T) (Moving.gated_sound _ _) (handles ok S T)

end After

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
