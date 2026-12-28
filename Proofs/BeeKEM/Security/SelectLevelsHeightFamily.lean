module

public import Proofs.BeeKEM.Security.SelectLevelsHeightScore
public import Proofs.BeeKEM.Security.SelectLevelsCrossings

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r H : Nat → Nat} (hh : ∀ z, 0 < h z) (hH : ∀ z, 0 < H z)
    (S : Setup P bits) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (upper : ∀ z, Nat.clog 2 (q z+2) ≤ H z)

include room upper

theorem flex_total_height (T : Tagged P bits m q σ r) :
    totalFlex hh S T = totalFlex hH S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold totalFlex
  congr 1
  funext i z k
  exact congrArg diff (Height.flex_rate (hh z) (S.K z) (S.e z) (S.S z) (S.independent z)
    k (flexPlayer T i z) (Actor.tagged_limit (fix T i) z)
    (room z) (hH z) (upper z) (S.enc z) (S.decode z))

theorem raw_total_height (A : Phase.Private.Original P bits m σ r) :
    totalRaw m q h hh S A = totalRaw m q H hH S A := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold totalRaw
  congr 1
  funext i z k
  exact congrArg diff (Height.raw_rate (hh z) (S.K z) (S.e z) (S.S z) (S.independent z)
    k (room z) (hH z) (upper z) (rawPlayer q A i z) (Actor.originals_limit q (fix A i) z))

theorem flex_ki_height (T : Tagged P bits m q σ r) :
    flexKI S hh T = flexKI S hH T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,Phase.Private.flex_eq,flex_total_height hh hH S room upper]

theorem raw_ki_height (A : Phase.Private.Original P bits m σ r) :
    rawKI S hh A q = rawKI S hH A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,Phase.Private.raw_eq,raw_total_height hh hH S room upper]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
