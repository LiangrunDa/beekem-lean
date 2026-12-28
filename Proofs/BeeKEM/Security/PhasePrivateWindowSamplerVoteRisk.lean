module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerVoteBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

variable (G : Sampler m q r s L W) (d : Nat → Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q) (Y : Training.Panel.Players P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

namespace Vote

open Lottery.Retry (hits mean_diff)
open Counting (Tickets)
open scoped ENNReal

variable (hd : ∀ z, 0 < d z)

open Profile (survival)
variable (b : Bool)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1))

include lim

theorem up (ok : Matches X Y b) :
    UpTo (magnitude (Binary.loss (budget s d) (G.plan d hd) hh S f r Y))
      (magnitude (Counting.fraction hh S f X (bad G d b))) := by
  refine ⟨fun z _ ↦ ENNReal.ofReal (1/(2:ℝ)^(z+1)),
    ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩,fun z k _ ↦ ?_⟩
  have nn := Binary.loss_nn (budget s d) (G.plan d hd) hh S f r Y z k
  rw [magnitude,abs_of_nonneg nn,exact_loss _ _ _ _ _ _ _ lim]
  have le := loss_le G d hh S f X Y b ok hd z (clipped q z k)
  exact (ENNReal.ofReal_le_ofReal le).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl))

omit lim in
theorem bound (B : Options m q r) (ok : Matches X Y b)
    (query : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1))
    (p : Amount)
    (step : UpTo (Residual.deficit p) (magnitude
      (Binary.loss (budget B.s B.d) (B.G.plan B.d B.hd) hh S f r Y))) :
    UpTo (Residual.deficit p)
      (magnitude (Counting.fraction hh S f X (bad B.G B.d b))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact step.trans (up B.G B.d hh S f X Y B.hd b query ok)

end Vote

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
