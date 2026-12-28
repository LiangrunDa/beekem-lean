module

public import Proofs.BeeKEM.Security.SelectLevelsRedactEnd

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

namespace PublicKeys

open Lottery.Retry (mean)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def flexValue (T : Tagged P bits m q σ r) : Curve m :=
  fun z k p ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ Redact.player (S.fill z) p (flexPlayer T i.val z ids)) k)

noncomputable def rawValue (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : Curve m :=
  fun z k p ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (Redact.player (S.fill z) p (rawPlayer q A i.val z)) k)

variable (T : Tagged P bits m q σ r) (A : Phase.Private.Original P bits m σ r)
    (w : Schedule q) (z k : Nat)

theorem flex_value (p : Veil.Plan (User (m z))) :
    flexCurve hh S (tagged S.fill w T) z (w.win z) p = flexValue hh S T z (w.win z) p := by
  unfold flexCurve flexValue
  apply congrArg mean
  funext i
  rw [flex_player,Redact.flex_rate]

theorem flex_last :
    atRow (flexValue hh S T) z k (q z+1) 0 = totalFlex hh S T z k := by
  unfold totalFlex Phase.Randomize.avg atRow flexValue
  apply congrArg mean
  funext i
  exact congrArg diff (Redact.flex_finish (S.fill z) _ _ _ _ _ _ _ _ (Actor.tagged_limit (fix T i.val) z))

theorem flex_exact :
    totalFlex hh S T z k - flexValue hh S T z k (Veil.quiet _) =
      ∑ d ∈ Finset.range (q z+1), ∑ i ∈ Finset.range k, step (flexValue hh S T) z k d i := by
  rw [telescope,flex_last]
  simp only [atRow,flexValue,Redact.start]

theorem raw_value (p : Veil.Plan (User (m z))) :
    rawCurve hh S q (original S.fill w A) z (w.win z) p = rawValue hh S q A z (w.win z) p := by
  unfold rawCurve rawValue
  apply congrArg mean
  funext i
  rw [raw_player,Redact.raw_rate]

theorem raw_last :
    atRow (rawValue hh S q A) z k (q z+1) 0 = totalRaw m q h hh S A z k := by
  unfold totalRaw Phase.Randomize.avg atRow rawValue
  apply congrArg mean
  funext i
  exact congrArg diff (Redact.raw_finish (S.fill z) _ _ _ _ _ _ (Actor.originals_limit q (fix A i.val) z))

theorem raw_exact :
    totalRaw m q h hh S A z k - rawValue hh S q A z k (Veil.quiet _) =
      ∑ d ∈ Finset.range (q z+1), ∑ i ∈ Finset.range k, step (rawValue hh S q A) z k d i := by
  rw [telescope,raw_last]
  simp only [atRow,rawValue,Redact.start]

end PublicKeys

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
