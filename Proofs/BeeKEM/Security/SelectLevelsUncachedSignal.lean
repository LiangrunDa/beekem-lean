module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedCurve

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

namespace Extra

open Distinct (Values Rank)
open Lottery.Retry (mean)

def row (d : Target.Selectors m q) : Rank q := fun z ↦ (d z).2.2.1

def cap (d : Target.Selectors m q) (z : Nat) := Uncached.quota (m z) (row d z)

theorem cap_le (d : Target.Selectors m q) (z : Nat) : cap d z ≤ q z + 1 :=
  (Uncached.quota_le _ _).trans (by omega)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (d : Target.Selectors m q)

noncomputable def flexSignal (T : Tagged P bits m q σ r) : Values :=
  fun z k b ↦ mean fun j : Fin (Phase.Private.count r z) ↦
    Uncached.slope (hh z) (S.K z) (S.e z) (S.fill z) (Derived.transform (S.enc z) (S.decode z))
      k (flexPlayer T j.val z) (row d z) (S.S z) b

theorem flex_above (T : Tagged P bits m q σ r) (z k b : Nat)
    (le : cap d z ≤ b) : flexSignal hh S d T z k b = 0 := by
  have zero (j : Fin (Phase.Private.count r z)) :=
    Uncached.above (hh z) (S.K z) (S.e z) (S.fill z) (Derived.transform (S.enc z) (S.decode z))
      k (flexPlayer T j.val z) (row d z) (S.S z) (Actor.tagged_limit (fix T j.val) z) b le
  unfold flexSignal mean
  simp only [zero,Finset.sum_const_zero,zero_div]

noncomputable def rawSignal (A : Phase.Private.Original P bits m σ r) : Values :=
  fun z k b ↦ mean fun j : Fin (Phase.Private.count r z) ↦
    Uncached.slope (hh z) (S.K z) (S.e z) (S.fill z) Data.unchanged
      k (fun _ ↦ rawPlayer q A j.val z) (row d z) (S.S z) b

theorem raw_above (A : Phase.Private.Original P bits m σ r) (z k b : Nat)
    (le : cap d z ≤ b) : rawSignal hh S d A z k b = 0 := by
  have zero (j : Fin (Phase.Private.count r z)) :=
    Uncached.above (hh z) (S.K z) (S.e z) (S.fill z) Data.unchanged
      k (fun _ ↦ rawPlayer q A j.val z) (row d z) (S.S z) (fun _ ↦ Actor.originals_limit q (fix A j.val) z) b le
  unfold rawSignal mean
  simp only [zero,Finset.sum_const_zero,zero_div]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_signal (T : Tagged P bits m q σ r) (before : Target.FlexBefore d T) (z k b : Nat) :
    flexSignal hh S d T z k b = Distinct.step (flexValue hh S (row d) T) z k b := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold flexSignal Distinct.step flexValue mean
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [Uncached.slope_eq (hh z) (S.K z) (S.e z) (S.fill z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T j.val z) (row d z) (S.S z) (Actor.tagged_limit (fix T j.val) z)
    ⟨d z,rfl,(before z j.val)⟩,Uncached.flex_value,Uncached.flex_value]
  rfl

theorem raw_signal (A : Phase.Private.Original P bits m σ r) (before : Target.RawBefore d A) (z k b : Nat) :
    rawSignal hh S d A z k b = Distinct.step (rawValue hh S (row d) A) z k b := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold rawSignal Distinct.step rawValue mean
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [Uncached.slope_eq (hh z) (S.K z) (S.e z) (S.fill z) Data.unchanged
    k (fun _ ↦ rawPlayer q A j.val z) (row d z) (S.S z) (fun _ ↦ Actor.originals_limit q (fix A j.val) z)
    ⟨d z,rfl,(fun _ ↦ before z j.val)⟩,Uncached.raw_value,Uncached.raw_value]

end Extra

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
