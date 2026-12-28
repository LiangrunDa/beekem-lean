module

public import Proofs.BeeKEM.PPT.Frontier.EndProbe
public import Proofs.BeeKEM.Security.SelectLevelsFoldWideSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Levels.Family.Disclosure.Reads
open Lottery.Retry (mean)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open FairRows
namespace EndClient

variable (m q d : Nat → Nat)

def covered : PublicEvent m := fun z k t ↦ Game.Accept k true t ∧ FairRows.Fits (q z) k (d z) t

def denied : PublicEvent m := fun z k t ↦ Game.Accept k true t ∧ ¬ FairRows.Fits (q z) k (d z) t

theorem split (z k : Nat) :
    Game.Accept (U := User (m z)) k true =
      fun t ↦ denied m q d z k t ∨ covered m q d z k t := by
  funext t
  simp only [denied,covered]
  apply propext
  tauto

theorem apart (z k : Nat) : ∀ t, covered m q d z k t → ¬denied m q d z k t :=
  fun _ yes no ↦ no.2 yes.2

variable {m q} (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_split (T : Tagged P bits m q σ r) (z k : Nat) :
    totalFlex hh S T z k = Many.flexGap hh S T (denied m q d) z k +
      Many.flexGap hh S T (covered m q d) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Many.flex_accept hh S T z k]
  unfold Many.flexGap
  simp only [split m q d z k, mean, ← add_div, ← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact Levels.Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)
    _ _ (apart m q d z k)

theorem raw_split (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (z k : Nat) :
    totalRaw m q h hh S D z k = Many.rawGap hh S D q (denied m q d) z k +
      Many.rawGap hh S D q (covered m q d) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Many.raw_accept hh S D q z k]
  unfold Many.rawGap
  simp only [split m q d z k, mean, ← add_div, ← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact Levels.Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q D j.val z) (S.S z)
    _ _ (apart m q d z k)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_clip (T : Tagged P bits m q σ r) (z k : Nat) :
    totalFlex hh S T z k = totalFlex hh S T z (clipped q z k) := by
  unfold totalFlex Phase.Randomize.avg Residual.flexTotal
  refine congrArg mean (funext fun j ↦ congrArg diff (funext fun b ↦ ?_))
  exact congrArg (Measure.real _) (Phase.derivedEvent_cap _ _
    (fun x ↦ Actor.tagged_limit (fix T j.val) z (Derived.tags x)) k b)

theorem raw_clip (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (z k : Nat) :
    totalRaw m q h hh S D z k = totalRaw m q h hh S D z (clipped q z k) := by
  unfold totalRaw Phase.Randomize.avg Residual.rawTotal
  refine congrArg mean (funext fun j ↦ congrArg diff (funext fun _ ↦ ?_))
  exact (Phase.original_capped _ (Actor.originals_limit q (fix D j.val) z)).output k _ _ _

end EndClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
