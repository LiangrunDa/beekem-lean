module

public import Proofs.BeeKEM.Security.SelectLevelsVeilLift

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

open Lottery.Retry (mean)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def flexCurve (T : Tagged P bits m q σ r) : Curve m :=
  fun z k p ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ Veil.limit p (flexPlayer T i.val z ids)) k)

noncomputable def rawCurve (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : Curve m :=
  fun z k p ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (Veil.limit p (rawPlayer q A i.val z)) k)

variable (T : Tagged P bits m q σ r) (A : Phase.Private.Original P bits m σ r)
    (w : Nat → Nat) (z k : Nat)

theorem flex_curve (u : Policy m) :
    totalFlex hh S (tagged u w T) z (w z) = flexCurve hh S T z (w z) (u.plan z) := by
  unfold totalFlex Phase.Randomize.avg flexCurve
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.flexTotal,flex_player,Veil.flex_rate]

theorem flex_last :
    atRow (flexCurve hh S T) z k (q z+1) 0 = totalFlex hh S T z k := by
  unfold totalFlex Phase.Randomize.avg atRow flexCurve
  apply congrArg mean
  funext i
  exact congrArg diff (Veil.flex_finish _ _ _ _ _ _ _ _ (Actor.tagged_limit (fix T i.val) z))

theorem flex_capped :
    totalFlex hh S T z k = totalFlex hh S T z (clipped q z k) := by
  unfold totalFlex Phase.Randomize.avg
  apply congrArg mean
  funext i
  apply congrArg diff
  funext b
  exact congrArg (Measure.real _) (Phase.derivedEvent_cap _ _
    (fun x ↦ Actor.tagged_limit (fix T i.val) z (Derived.tags x)) k b)

theorem raw_curve (u : Policy m) :
    totalRaw m q h hh S (original u w A) z (w z) = rawCurve hh S q A z (w z) (u.plan z) := by
  unfold totalRaw Phase.Randomize.avg rawCurve
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.rawTotal,raw_player,Veil.raw_rate]

theorem raw_last :
    atRow (rawCurve hh S q A) z k (q z+1) 0 = totalRaw m q h hh S A z k := by
  unfold totalRaw Phase.Randomize.avg atRow rawCurve
  apply congrArg mean
  funext i
  exact congrArg diff (Veil.raw_finish _ _ _ _ _ _ (Actor.originals_limit q (fix A i.val) z))

theorem raw_capped :
    totalRaw m q h hh S A z k = totalRaw m q h hh S A z (clipped q z k) := by
  unfold totalRaw Phase.Randomize.avg
  apply congrArg mean
  funext i
  apply congrArg diff
  funext b
  exact (Phase.original_capped _ (Actor.originals_limit q (fix A i.val) z)).output k _ _ _

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
