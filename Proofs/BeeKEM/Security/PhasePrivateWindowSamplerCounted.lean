module

public import Proofs.BeeKEM.Security.PhasePrivateWindowMomentTail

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
    (X Y : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Lottery.Retry (hits Dense)
open Counting.Moment (Weight high Bound Tail)

def inverse {w : Nat} (p : Fin w → Bool) : Option Nat :=
  if (hits p).card = 0 then none else some ((w-1) / (hits p).card)

theorem high_inverse {w : Nat} (hw : 0 < w) (p : Fin w → Bool) (u : Nat) :
    high u (inverse p) = true ↔ ¬ Lottery.Retry.Dense u p := by
  unfold inverse Lottery.Retry.Dense
  split
  next eq => simp [high,eq,hw.ne']
  next ne =>
    rw [high,decide_eq_true_eq,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ne)]
    omega

def low : Counting.Rule m r := fun z j k t ↦ high (d z) (inverse (G.probe z j k t))

def cost : Weight (Counting.Tickets S m q h r) :=
  fun z k u ↦ inverse (G.probe z u.1 k (Counting.record hh S f X r z k u))

theorem low_iff (z k : Nat) (j : Fin (count r z)) (t : Transcript (User (m z))) :
    G.low d z j k t = true ↔ ¬ Lottery.Retry.Dense (d z) (G.probe z j k t) :=
  high_inverse (by unfold count; positivity) _ _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (lim : ∀ j z u, Game.QueryBound (X j z u) (q z+1))

include lim

theorem fraction_eq : Counting.fraction hh S f X (G.low d) = G.lack d hh S f X := by
  funext z k
  rw [Counting.exact_fraction hh S f X _ lim]
  unfold lack
  apply congrArg mean
  funext j
  simp only [low_iff,sparse]

theorem at_iff (i : Nat) : Accuracy i (magnitude (G.lack d hh S f X)) ↔
    Counting.At hh S f X (G.low d) i := by
  rw [← G.fraction_eq d hh S f X lim]
  exact Counting.at_iff _ _ _ _ _ _

theorem often_iff : G.Often d hh S f X ↔
    Filtered.Risk.SmallCount q (Counting.flag hh S f X (G.low d)) := by
  change UniformSmall (magnitude (G.lack d hh S f X)) ↔ _
  rw [← G.fraction_eq d hh S f X lim]
  exact Filtered.Risk.count_iff _ (Counting.positive S m q h r)

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
