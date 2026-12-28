module

public import Proofs.BeeKEM.Security.PhasePrivateJoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

open Randomize (product)
open Common
open Oracle
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.FixedCoins (Algorithm Algorithms)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (originals tagged)
open Randomize.Meter (Mode)
open Joint.Meter (simulate)
open Learning.Meter (every_valid)

variable {P : Nat → Suite} {bits m q h N r : Nat → Nat} {σ : Nat → Type}
    {J : Cuts q N} {ι : Type*}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

open Residual (magnitude)
open Prune.Tally (FiniteBalance)
open Randomize (avg)
open Oracle.RandomBits (SameTraining)

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q) (r : Nat → Nat)
    (c : Algorithm bits m q N) (d : Nat)

def records (J : Cuts q N) := joint r fun i ↦ Tally.poll J hh S.K S.e f (X i) c.plan
  (S.T.draws m q h) (S.T.positive m q h) (BatchFit.trials m q c.groups c.width d)

def direct := joint r fun i ↦ Filtered.direct hh S.K S.e f (X i) (S.T.draws m q h)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (lim : ∀ i z a, Game.QueryBound (X i z a) (q z+1))

include lim

theorem count_iff (stable : SameTraining c.plan J P h) :
    UniformSmall (magnitude (avg (count r) (fun i ↦
      Sampling.Unary.residual S J hh f (X i) c d))) ↔
      FiniteBalance q (records S hh f X r c d J) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply joint_iff
  · intro i z k
    exact Tally.remainder_eq c.plan (S.T.positive m q h) _ (lim i)
      (S.law.exact m q h S.independent) z k
  · intro i
    exact Tally.poll_cap J hh S.K S.e f (S.T.draws m q h)
      (S.T.positive m q h) _ (lim i) stable
  · exact Tally.card_pos J (width_pos bits q (S.T.positive m q h)) bits _

theorem direct_iff (J : Cuts q (fun _ ↦ 1)) :
    UniformSmall (magnitude (avg (count r) (fun i ↦
      Filtered.outsideScore J hh S.K S.e S.S f (X i)))) ↔
      FiniteBalance q (direct S hh f X r) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply joint_iff
  · intro i z k
    rw [Filtered.whole _ _ _ _ _ _ (lim i),
      Filtered.remaining_eq (lim i) (S.law.exact m q h S.independent)]
  · exact fun i ↦ Filtered.direct_cap (lim i)
  · intro z
    rw [Fintype.card_fin]
    exact width_pos bits q (S.T.positive m q h) z

end Proofs.BeeKEM.Security.Live.Phase.Private
