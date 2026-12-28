module

public import Proofs.BeeKEM.PPT.Frontier.EndPanel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace FairRows

open Phase.Learning.BatchFit.Prune
open Sampler.Profile
open Lottery.Retry (hits)
open Oracle.RandomBits (clipped)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q h r d : Nat → Nat}
    {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X Y : Training.Panel.Players P bits m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem panel_equation (pos : ∀ z, 0 < d z)
    (lim : ∀ a j z ids, Game.QueryBound (X a j z ids) (q z+1))
    (agree : ∀ a z (j : Fin (Phase.Private.count r z)) (v : Fin (Phase.Private.count (Budget m q d) z)),
      Y a (Extra.join r (Budget m q d) z (j,v)).val z = X a j.val z) :
    ((sampler m q r).plan d pos).residual hh S f (Extra.width r (Budget m q d)) Y =
      portionLeft d hh S f r X := by
  funext z k
  have eq := equation (sampler m q r) d hh S f (X (clipped q z k)) (Y (clipped q z k))
    pos (lim _) (agree _)
  trans ((sampler m q r).plan d pos).residual hh S f (Extra.width r (Budget m q d))
    (fun _ ↦ Y (clipped q z k)) z k
  · unfold Book.residual Phase.Randomize.avg
    refine congrArg mean (funext fun i ↦ ?_)
    unfold Book.lost Cap.amount clipped
    rfl
  · unfold Budget
    rw [eq]
    unfold Sampler.Profile.remainder portionLeft Cap.amount clipped
    rfl

theorem Scored.finish (pos : ∀ z, 0 < d z) {p : Residual.Amount}
    (lim : ∀ a j z ids, Game.QueryBound (X a j z ids) (q z+1))
    (agree : ∀ a z (j : Fin (Phase.Private.count r z)) (v : Fin (Phase.Private.count (Budget m q d) z)),
      Y a (Extra.join r (Budget m q d) z (j,v)).val z = X a j.val z)
    (ok : Scored d hh S f r X)
    (bound : Residual.Close p
      (((sampler m q r).plan d pos).residual hh S f (Extra.width r (Budget m q d)) Y)) :
    UniformSmall (magnitude p) := by
  rw [panel_equation pos lim agree] at bound
  exact bound.iff_small.mpr (ok.small pos)

end FairRows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
