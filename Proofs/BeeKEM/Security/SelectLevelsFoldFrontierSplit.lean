module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierTerms

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace FrontierBound

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem flex_split (T : Tagged P bits m q σ r) (d : Nat) (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    Many.flexGap hh S T (Many.someSlot (CountTests.residual m q (budget q d))) z k =
      Many.flexGap hh S T (cold m q) z k + Many.flexGap hh S T (tail m q d) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold Many.flexGap
  simp only [Lottery.Retry.mean,← add_div,← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have same := Replay.Script.rate (high := Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j.val z) (S.S z)
    (Actor.tagged_limit (fix T j.val) z) (Family.space q z) (hh z)
    (split m q d z k pos cap)
  exact (congrArg diff same).trans (Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)
    _ _ (fun _ yes ↦ yes.2))

theorem raw_split (A : Phase.Private.Original P bits m σ r) (d : Nat)
    (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    Many.rawGap hh S A q (Many.someSlot (CountTests.residual m q (budget q d))) z k =
      Many.rawGap hh S A q (cold m q) z k + Many.rawGap hh S A q (tail m q d) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold Many.rawGap
  simp only [Lottery.Retry.mean,← add_div,← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have same := Replay.Script.rate (high := Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged (fun _ ↦ rawPlayer q A j.val z) (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A j.val) z) (Family.space q z) (hh z)
    (split m q d z k pos cap)
  exact (congrArg diff same).trans (Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z) _ _ (fun _ yes ↦ yes.2))

end FrontierBound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
