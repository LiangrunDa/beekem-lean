module

public import Proofs.BeeKEM.PPT.Frontier.BeaconTruth
public import Proofs.BeeKEM.PPT.Frontier.BeaconProgram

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

namespace Beacon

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
open Porch (codeMask breadth)
open Classical

open After (lift restrict missed)
open Notice (transform)
variable {G : Moving.Plans m q L r}

def reached (G : Moving.Plans m q L r) : Records.Criteria m q r :=
  fun z k a i t ↦ ∃ j, Covers (restrict (free t) (((G z k a i).policy j).atLog t)) (pos z) k i t

theorem safe (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (G : Moving.Plans m q L r) : Porch.Safe (survey S T) (lift G) := by
  intro z k a i ids pk sk sk' u j other
  simp only [survey,After.lift_initial,Bool.and_eq_true]
  intro on
  apply congrArg codeMask
  by_cases inj : Function.Injective pk
  · simp only [mask,ite_eq_left inj] at on ⊢
    let w := side S m q z (seed S m q z)
    exact stable (pos z) (flavor S true z) (S.fill z) k (flexPlayer T a.val z) (S.pad z)
      w.1.1.1 (ReadTree.cut (FlexEnd.At.cut i false) (Position.extend w.1.1.2 (S.pad z)))
      ids pk sk sk' u inj other on.1
  simp only [mask,ite_eq_right inj]

theorem handles (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (G : Moving.Plans m q L r) :
    After.HandlesDistinct S T (survey S T) (Moving.auto (lift G)) (reached G) := by
  intro z k _ _ a i x y t l inj run hit
  have good : Function.Injective (Intake.initial x) := by
    intro u v eq
    exact Sum.inl.inj (inj (show Wide.table x (Wide.init u) = Wide.table x (Wide.init v) from eq))
  have sig : l = codeMask (free t) := by
    apply congrArg codeMask
    rw [mask,ite_eq_left good]
    let w := side S m q z (seed S m q z)
    exact true_early (pos z) (flavor S true z) (S.fill z) k (flexPlayer T a.val z) (S.pad z)
      x (ReadTree.cut (FlexEnd.At.cut i false) (Position.extend w.1.1.2 (S.pad z)))
      (S.K z) (S.e z) (transform S m q z) w.1.1.1 y good
  rw [sig]
  unfold Notice.branch
  rw [← Moving.auto_iff _ _ _ _ _ t run hit]
  exact exists_congr fun j ↦ iff_of_eq (congrArg (fun M ↦ Covers M (pos z) k i t)
    (After.lift_at G z k a i (free t) j t).symm)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (v : Moving.Printed G) :
    Residual.Close (totalFlex pos S T) (missed S T (reached G)) := by
  obtain ⟨u⟩ := efficient b client
  let w := Notice.wider p ((Notice.defaultFast p u.width).prints p)
  exact After.reduction_distinct b hk se client u (Moving.auto_print w (After.lift_print p v))
    (safe S T G).auto (Moving.auto_sound _) (handles S T G)

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
