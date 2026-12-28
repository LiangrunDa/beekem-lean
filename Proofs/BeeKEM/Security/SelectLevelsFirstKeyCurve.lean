module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyFamily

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

namespace Distinct

abbrev Values := Nat → Nat → Nat → ℝ

noncomputable def step (F : Values) (z k b : Nat) := F z k (b+1) - F z k b

theorem telescope (F : Values) (z k d : Nat) :
    ∑ b ∈ Finset.range d, step F z k b = F z k d - F z k 0 :=
  Finset.sum_range_sub (F z k) d

open Lottery.Retry (mean)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def flexValue (T : Tagged P bits m q σ r) : Values :=
  fun z k b ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ FirstKey.player (S.fill z) k b (flexPlayer T i.val z ids)) k)

noncomputable def rawValue (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : Values :=
  fun z k b ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (FirstKey.player (S.fill z) k b (rawPlayer q A i.val z)) k)

variable (T : Tagged P bits m q σ r) (A : Phase.Private.Original P bits m σ r)
    (w : Schedule q) (z k : Nat)

theorem flex_value (a : Nat → Nat) :
    totalFlex hh S (tagged S.fill w a T) z (w.win z) = flexValue hh S T z (w.win z) (a z) := by
  unfold totalFlex Phase.Randomize.avg flexValue
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.flexTotal,flex_player]

theorem flex_first :
    flexValue hh S T z k 0 = PublicKeys.flexValue hh S T z k (Veil.quiet _) := by
  unfold flexValue PublicKeys.flexValue
  apply congrArg mean
  funext i
  exact congrArg diff (FirstKey.flex_start (S.fill z) _ _ _ _ _ _ _ _)

theorem flex_last :
    flexValue hh S T z k (q z+1) = totalFlex hh S T z k := by
  unfold totalFlex Phase.Randomize.avg flexValue
  apply congrArg mean
  funext i
  exact congrArg diff (FirstKey.flex_finish (S.fill z) _ _ _ _ _ _ _ _ (Actor.tagged_limit (fix T i.val) z))

theorem flex_exact :
    totalFlex hh S T z k - PublicKeys.flexValue hh S T z k (Veil.quiet _) =
      ∑ b ∈ Finset.range (q z+1), step (flexValue hh S T) z k b := by
  rw [telescope,flex_last,flex_first]

theorem raw_value (a : Nat → Nat) :
    totalRaw m q h hh S (original S.fill w a A) z (w.win z) = rawValue hh S q A z (w.win z) (a z) := by
  unfold totalRaw Phase.Randomize.avg rawValue
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.rawTotal,raw_player]

theorem raw_first :
    rawValue hh S q A z k 0 = PublicKeys.rawValue hh S q A z k (Veil.quiet _) := by
  unfold rawValue PublicKeys.rawValue
  apply congrArg mean
  funext i
  exact congrArg diff (FirstKey.raw_start (S.fill z) _ _ _ _ _ _)

theorem raw_last :
    rawValue hh S q A z k (q z+1) = totalRaw m q h hh S A z k := by
  unfold totalRaw Phase.Randomize.avg rawValue
  apply congrArg mean
  funext i
  exact congrArg diff (FirstKey.raw_finish (S.fill z) _ _ _ _ _ _ (Actor.originals_limit q (fix A i.val) z))

theorem raw_exact :
    totalRaw m q h hh S A z k - PublicKeys.rawValue hh S q A z k (Veil.quiet _) =
      ∑ b ∈ Finset.range (q z+1), step (rawValue hh S q A) z k b := by
  rw [telescope,raw_last,raw_first]

end Distinct

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
