module

public import Proofs.BeeKEM.Security.SelectLevelsFilterFamily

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

namespace Separation

open Forecast (expanded longer upper Memory FlexOne RawOne)
open Lottery.Retry (mean)

abbrev Rows (q L : Nat → Nat) := ∀ z, Nat → Fin (FilterBook.count (q z) (L z)) → ℝ

noncomputable def inside (F : Rows q L) : Amount := fun z k ↦ ∑ d, F z k d

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits) (a : Target.Selectors m q)

noncomputable def flexRows (T : Tagged P bits m q σ r) : Rows q L :=
  fun z k d ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ FilterBook.part k (a z).2.2.1 d (flexPlayer T i.val z ids)) k)

noncomputable def rawRows (A : Phase.Private.Original P bits m σ r) : Rows q L :=
  fun z k d ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (FilterBook.part k (a z).2.2.1 d (rawPlayer q A i.val z)) k)

noncomputable def flexRest (T : Tagged P bits m q σ r) (L : Nat → Nat) : Amount :=
  fun z k ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    FilterBook.rest (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z)) k
      (flexPlayer T i.val z) (a z).2.2.1 (S.S z) (L z)

noncomputable def rawRest (A : Phase.Private.Original P bits m σ r) (L : Nat → Nat) : Amount :=
  fun z k ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    FilterBook.rest (hh z) (S.K z) (S.e z) Data.unchanged k
      (fun _ ↦ rawPlayer q A i.val z) (a z).2.2.1 (S.S z) (L z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r} (L : Nat → Nat)

theorem flex_decompose (before : Target.FlexBefore a T) (z k : Nat) :
    totalFlex hh S T z k - flexRest hh S a T L z k = inside (flexRows (L := L) hh S a T) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold inside totalFlex Phase.Randomize.avg flexRows flexRest
  apply Forecast.average
  intro i
  exact FilterBook.flex_sum (hh z) (S.K z) (S.e z) k (S.S z) (L z)
    (S.enc z) (S.decode z) (flexPlayer T i.val z) (before z i.val) (Actor.tagged_limit (fix T i.val) z)

theorem raw_decompose (before : Target.RawBefore a A) (z k : Nat) :
    totalRaw m q h hh S A z k - rawRest hh S a A L z k = inside (rawRows (L := L) hh S a A) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold inside totalRaw Phase.Randomize.avg rawRows rawRest
  apply Forecast.average
  intro i
  exact FilterBook.raw_sum (hh z) (S.K z) (S.e z) k (S.S z) (L z) (rawPlayer q A i.val z)
    (before z i.val) (Actor.originals_limit q (fix A i.val) z)

end Separation

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
