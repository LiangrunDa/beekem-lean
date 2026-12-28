module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysLift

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

namespace Timely

def targets (m : Nat → Nat) (c : Distinct.Rank q) : Target.Selectors m q :=
  fun z ↦ (0,0,c z,0)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (w : Schedule q) (c : Distinct.Rank q)

open Lottery.Retry (mean)

theorem flex_strip
    (good : ∀ z i ids, LateKeys.Respects ((c z).val+1) (flexPlayer T i z ids)) (z : Nat) :
    totalFlex hh S (tagged (targets m c) w
      (PublicKeys.tagged S.fill w T)) z (w.win z) = totalFlex hh S T z (w.win z) := by
  unfold totalFlex Phase.Randomize.avg
  apply congrArg mean
  funext i
  dsimp only
  simp only [Residual.flexTotal,flex_player,PublicKeys.flex_player,LateKeys.flex_rate,plan,targets,
    LateKeys.flex_size_rate]
  have eq ids := good z i.val ids (S.fill z)
  simp only [eq]

theorem raw_strip
    (good : ∀ z i, LateKeys.Respects ((c z).val+1) (rawPlayer q A i z)) (z : Nat) :
    totalRaw m q h hh S (original (targets m c) w
      (PublicKeys.original S.fill w A)) z (w.win z) = totalRaw m q h hh S A z (w.win z) := by
  unfold totalRaw Phase.Randomize.avg
  apply congrArg mean
  funext i
  dsimp only
  simp only [Residual.rawTotal,raw_player,PublicKeys.raw_player,LateKeys.raw_rate,plan,targets,
    LateKeys.raw_size_rate]
  rw [good z i.val (S.fill z)]

end Timely

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
