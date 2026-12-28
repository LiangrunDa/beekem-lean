module

public import Proofs.BeeKEM.Security.SelectLevelsSummitFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Adaptive

open Distinct (Rank)
open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def flexRows (T : Tagged P bits m q σ r) : Rows q :=
  fun z k a ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ Summit.part (a.val+1) (flexPlayer T i.val z ids)) k)

theorem flex_selected (T : Tagged P bits m q σ r) (c : Rank q) (z k : Nat) :
    totalFlex hh S (tagged c T) z k = flexRows hh S T z k (c z) := by
  unfold totalFlex Phase.Randomize.avg flexRows
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.flexTotal,flex_player]

noncomputable def rawRows (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : Rows q :=
  fun z k a ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (Summit.part (a.val+1) (rawPlayer q A i.val z)) k)

theorem raw_selected (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) (c : Rank q) (z k : Nat) :
    totalRaw m q h hh S (original c A) z k = rawRows hh S q A z k (c z) := by
  unfold totalRaw Phase.Randomize.avg rawRows
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.rawTotal,raw_player]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_total (T : Tagged P bits m q σ r) (z k : Nat) :
    totalFlex hh S T z k = total (flexRows hh S T) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold total totalFlex Phase.Randomize.avg flexRows
  rw [← Phase.Learning.mean_sum]
  apply congrArg mean
  funext i
  exact Summit.flex_rate (hh z) (S.K z) (S.e z) (S.S z) k
    (S.enc z) (S.decode z) (flexPlayer T i.val z) (Actor.tagged_limit (fix T i.val) z)

theorem raw_total (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) (z k : Nat) :
    totalRaw m q h hh S A z k = total (rawRows hh S q A) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold total totalRaw Phase.Randomize.avg rawRows
  rw [← Phase.Learning.mean_sum]
  apply congrArg mean
  funext i
  exact Summit.raw_rate (hh z) (S.K z) (S.e z) (S.S z) k
    (q z) (rawPlayer q A i.val z) (Actor.originals_limit q (fix A i.val) z)

end Adaptive

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
