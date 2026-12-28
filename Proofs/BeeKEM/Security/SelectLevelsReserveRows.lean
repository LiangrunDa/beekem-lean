module

public import Proofs.BeeKEM.Security.SelectLevelsReserveFamily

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

namespace Forecast

open Lottery.Retry (mean)

abbrev Rows (m q : Nat → Nat) := ∀ z : Nat, Nat → Reserve.Plan (m z) (q z) → ℝ

def inside (E : Menus m q) (R : Rows m q) : Amount :=
  fun z k ↦ ∑ d ∈ E z, R z k d

theorem average {X : Type} {u : Nat} (L : Finset X) (g v : Fin u → ℝ)
    (r : Fin u → X → ℝ) (eq : ∀ i, g i - v i = ∑ d ∈ L, r i d) :
    mean g - mean v = ∑ d ∈ L, mean (fun i ↦ r i d) := by
  simp only [mean,← sub_div,← Finset.sum_sub_distrib,eq,← Finset.sum_div]
  rw [Finset.sum_comm]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits) (a : Target.Selectors m q)

noncomputable def flexRows (T : Tagged P bits m q σ r) : Rows m q :=
  fun z k d ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ Reserve.part d k (a z).2.2.1 (flexPlayer T i.val z ids)) k)

noncomputable def rawRows (A : Phase.Private.Original P bits m σ r) : Rows m q :=
  fun z k d ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (Reserve.part d k (a z).2.2.1 (rawPlayer q A i.val z)) k)

noncomputable def flexRest (T : Tagged P bits m q σ r) (E : Menus m q) : Amount :=
  fun z k ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    Reserve.rest (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z)) k
      (flexPlayer T i.val z) (a z).2.2.1 (S.S z) (E z)

noncomputable def rawRest (A : Phase.Private.Original P bits m σ r) (E : Menus m q) : Amount :=
  fun z k ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    Reserve.rest (hh z) (S.K z) (S.e z) Data.unchanged k
      (fun _ ↦ rawPlayer q A i.val z) (a z).2.2.1 (S.S z) (E z)

theorem flex_empty (T : Tagged P bits m q σ r) (z k : Nat) :
    flexRest hh S a T (fun _ ↦ Finset.univ) z k = 0 := by
  simp [flexRest,Reserve.rest_all,mean]

theorem raw_empty (A : Phase.Private.Original P bits m σ r) (z k : Nat) :
    rawRest hh S a A (fun _ ↦ Finset.univ) z k = 0 := by
  simp [rawRest,Reserve.rest_all,mean]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r} (E : Menus m q)

theorem flex_decompose (before : Target.FlexBefore a T) (z k : Nat) :
    totalFlex hh S T z k - flexRest hh S a T E z k = inside E (flexRows hh S a T) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold inside totalFlex Phase.Randomize.avg flexRows flexRest
  apply average
  intro i
  exact Reserve.flex_sum (hh z) (S.K z) (S.e z) (S.S z) k (E z)
    (S.enc z) (S.decode z) (flexPlayer T i.val z) (before z i.val) (Actor.tagged_limit (fix T i.val) z)

theorem raw_decompose (before : Target.RawBefore a A) (z k : Nat) :
    totalRaw m q h hh S A z k - rawRest hh S a A E z k = inside E (rawRows hh S a A) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold inside totalRaw Phase.Randomize.avg rawRows rawRest
  apply average
  intro i
  exact Reserve.raw_sum (hh z) (S.K z) (S.e z) (S.S z) k (E z) (rawPlayer q A i.val z)
    (before z i.val) (Actor.originals_limit q (fix A i.val) z)

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
