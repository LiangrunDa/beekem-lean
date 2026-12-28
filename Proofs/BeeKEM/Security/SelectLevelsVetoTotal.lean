module

public import Proofs.BeeKEM.Security.SelectLevelsVetoFamily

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

namespace Screening

open Lottery.Retry (mean)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (p : Tests P bits m σ)

theorem flex_total (T : Tagged P bits m q σ r) (z k : Nat) :
    totalFlex hh S T z k =
      totalFlex hh S (tagged p true T) z k + totalFlex hh S (tagged p false T) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold totalFlex Phase.Randomize.avg
  rw [← Common.Sample.mean_add]
  apply congrArg mean
  funext i
  exact Veto.flex_rate (hh z) (S.K z) (S.e z) (S.S z) (p z) k
    (S.enc z) (S.decode z) (fix T i.val z)

theorem raw_total (A : Phase.Private.Original P bits m σ r) (z k : Nat) :
    totalRaw m q h hh S A z k =
      totalRaw m q h hh S (original p true A) z k + totalRaw m q h hh S (original p false A) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold totalRaw Phase.Randomize.avg
  rw [← Common.Sample.mean_add]
  apply congrArg mean
  funext i
  exact Veto.raw_rate (hh z) (S.K z) (S.e z) (S.S z) (p z) k
    (q z) (fix A i.val z)

theorem small_iff {x y t : Amount} (eq : ∀ z k, x z k = y z k + t z k)
    (safe : UniformSmall (magnitude y)) :
    UniformSmall (magnitude x) ↔ UniformSmall (magnitude t) := by
  apply Residual.Close.iff_small
  refine safe.mono fun z k _ ↦ ?_
  simp only [magnitude,eq,add_sub_cancel_right,le_refl]

end Screening

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
