module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedSignal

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

open Finset

noncomputable def mass (d : Target.Selectors m q) (F : Values) : Amount :=
  fun z k ↦ ∑ b ∈ range (cap d z), |F z k b|

def Each (q : Nat → Nat) (F : Values) : Prop :=
  ∀ w : Schedule q, ∀ j : Rank q,
    Negligible (fun z ↦ ENNReal.ofReal |F z (w.win z) (j z).val|)

theorem shorten (d : Target.Selectors m q) (z : Nat) (g : Nat → ℝ)
    (stop : ∀ b, cap d z ≤ b → g b = 0) :
    ∑ b ∈ range (cap d z), g b = ∑ b ∈ range (q z+1), g b :=
  sum_subset (range_mono (cap_le d z)) (fun b _ bad ↦ stop b (not_lt.mp (mt mem_range.mpr bad)))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (d : Target.Selectors m q)

section
variable (T : Tagged P bits m q σ r) (before : Target.FlexBefore d T)
include before

theorem flex_sum (z k : Nat) :
    ∑ b ∈ range (cap d z), flexSignal hh S d T z k b =
      totalFlex hh S T z k - Stored.flexBase hh S (row d) T z k := by
  rw [shorten d z _ (flex_above hh S d T z k),flex_exact]
  simp only [flex_signal hh S d T before]

theorem flex_mass :
    mass d (flexSignal hh S d T) = Distinct.variation (flexValue hh S (row d) T) q := by
  funext z k
  unfold mass Distinct.variation
  rw [shorten d z _ (fun b le ↦ by rw [flex_above hh S d T z k b le,abs_zero])]
  simp only [flex_signal hh S d T before]

theorem flex_each :
    Each q (flexSignal hh S d T) ↔ Distinct.Single (flexValue hh S (row d) T) q := by
  simp only [Each,Distinct.Single,flex_signal hh S d T before]

end

section
variable (A : Phase.Private.Original P bits m σ r) (before : Target.RawBefore d A)
include before

theorem raw_sum (z k : Nat) :
    ∑ b ∈ range (cap d z), rawSignal hh S d A z k b =
      totalRaw m q h hh S A z k - Stored.rawBase hh S (row d) A z k := by
  rw [shorten d z _ (raw_above hh S d A z k),raw_exact]
  simp only [raw_signal hh S d A before]

theorem raw_mass :
    mass d (rawSignal hh S d A) = Distinct.variation (rawValue hh S (row d) A) q := by
  funext z k
  unfold mass Distinct.variation
  rw [shorten d z _ (fun b le ↦ by rw [raw_above hh S d A z k b le,abs_zero])]
  simp only [raw_signal hh S d A before]

theorem raw_each :
    Each q (rawSignal hh S d A) ↔ Distinct.Single (rawValue hh S (row d) A) q := by
  simp only [Each,Distinct.Single,raw_signal hh S d A before]

end

end Extra

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
