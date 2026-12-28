module

public import Proofs.BeeKEM.Security.VisibleRouteSecretRate
public import Proofs.BeeKEM.Security.VisibleRouteLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret

open Agreement IdealSecret SingleChallenge Batch.Path MeasureTheory
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Levels.Family (one_tape)
open Levels.Family.Disclosure
open Levels.Family.Pinned (Schedule)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (fill : ∀ z, (P z).SK)
    (T : Tagged P bits m q σ r) (A : Phase.Private.Original P bits m σ r)
    (w : Schedule q) (z k : Nat)

noncomputable def flexValue (z k a : Nat) : ℝ :=
  mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ player (fill z) a (flexPlayer T i.val z ids)) k)

noncomputable def rawValue (q : Nat → Nat) (z k a : Nat) : ℝ :=
  mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (player (fill z) a (rawPlayer q A i.val z)) k)

theorem flex_value (a : Nat → Nat) :
    totalFlex hh S (Prefix.flex a (PublicKeys.tagged fill w T)) z (w.win z) =
      flexValue hh S fill T z (w.win z) (a z) := by
  unfold totalFlex Phase.Randomize.avg flexValue
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.flexTotal,Prefix.flex_player,PublicKeys.flex_player,flex_rate]

theorem raw_value (a : Nat → Nat) :
    totalRaw m q h hh S (Prefix.raw a (PublicKeys.original fill w A)) z (w.win z) =
      rawValue hh S fill A q z (w.win z) (a z) := by
  unfold totalRaw Phase.Randomize.avg rawValue
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.rawTotal,Prefix.raw_player,PublicKeys.raw_player,raw_rate]

theorem flex_base :
    totalFlex hh S (VisibleRoute.flex (PublicKeys.tagged fill w T)) z (w.win z) =
      flexValue hh S fill T z (w.win z) 0 :=
  flex_value hh S fill T w z (fun _ ↦ 0)

theorem raw_base :
    totalRaw m q h hh S (VisibleRoute.raw (PublicKeys.original fill w A)) z (w.win z) =
      rawValue hh S fill A q z (w.win z) 0 :=
  raw_value hh S fill A w z (fun _ ↦ 0)

theorem flex_end :
    flexValue hh S fill T z k (Prefix.length m q z) = totalFlex hh S T z k := by
  unfold totalFlex Phase.Randomize.avg flexValue
  apply congrArg mean
  funext i
  apply congrArg diff
  have same (ids : Slot (q z) → (P z).PK) :
      player (fill z) (Prefix.length m q z) (flexPlayer T i.val z ids) = flexPlayer T i.val z ids :=
    finish _ (Actor.tagged_limit (fix T i.val) z ids)
  simp only [same]

theorem raw_end :
    rawValue hh S fill A q z k (Prefix.length m q z) = totalRaw m q h hh S A z k := by
  unfold totalRaw Phase.Randomize.avg rawValue
  apply congrArg mean
  funext i
  dsimp only
  have same : player (fill z) (Prefix.length m q z) (rawPlayer q A i.val z) = rawPlayer q A i.val z :=
    finish _ (Actor.originals_limit q (fix A i.val) z)
  rw [same,Residual.rawTotal]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret
