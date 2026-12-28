module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesFair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

variable (G : Work m q L) (C : Judges G) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (d : Target.Selectors m q) (T : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0))
    (A : Phase.Private.Original P bits m σ (fun _ ↦ 0))

local notation "N" => sizes m q h
local notation "R" => sites L d

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]

local notation "src" => Plain.inputs m q h S.S bits
local notation "len" => Atomic.length P bits

section Flex

local notation "ownLaw" => fun z ↦ Flex.own (src z) (bits z) (h z) (N z)
local notation "suite" => flexGames S m q h len

theorem flex_key_gap (z k : Nat) :
    (OneKey.programs (flexKeys G hh S d T) (fun z ↦ N z+1) z k).gap (OneKey.game suite z) ≤
      2 * RandomBits.keyGap (S.S z).pairs (S.S z).keys (flexShare G C hh S d T z k) := by
  have generated := RandomBits.key_law (μ := ownLaw) R h (fun z ↦ N z+1) S.law
    (RandomBits.tagged_law bits m q h S.law S.independent) z
  have step := Online.Adaptive.flex_request (G z k) (C z k) (hh z) (S.enc z)
    (S.fill z) k (fix T 0 z) (S.pad z) (d z).2.2.1 (S.S z)
  erw [Averaging.Sampler.gap, ← step true, ← step false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact RandomBits.attached (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys) generated
    (Meter.DerivedCode.request (location G d z k) (flexDevice G C hh S d T z k))
    (fun b c w ↦ (c (OneKey.Meter.challenge b w)).value)

theorem flex_cipher_gap (z k : Nat) :
    (Single.programs (flexCipher G hh S d T) N z k).gap (Single.game suite z) ≤
      2 * RandomBits.cipherGap (S.S z).keys (S.S z).coins (flexEnc G C hh S d T z k) := by
  have generated := RandomBits.cipher_law (μ := ownLaw) R h N S.law
    (RandomBits.tagged_law bits m q h S.law S.independent) z
  have step := Online.Adaptive.flex_encrypt (G z k) (C z k) (hh z) (S.enc z)
    (S.fill z) k (fix T 0 z) (S.pad z) (d z).2.2.1 (S.S z)
  erw [Averaging.Sampler.gap, ← step true, ← step false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact RandomBits.attached ((S.S z).keys.prod (S.S z).coins) generated
    (Meter.DerivedCode.encrypt (location G d z k) (flexDevice G C hh S d T z k))
    (fun b c w ↦ (Single.Meter.serve c (Single.Meter.challenge b w.1 w.2)).value)

end Flex

section Raw

local notation "ownLaw" => fun z ↦ Raw.own (src z) (bits z) (h z) (N z)
local notation "suite" => rawGames S m q h len

theorem raw_key_gap (z k : Nat) :
    (OneKey.programs (rawKeys G hh S d A) N z k).gap (OneKey.game suite z) ≤
      2 * RandomBits.keyGap (S.S z).pairs (S.S z).keys (rawShare G C hh S d A z k) := by
  have generated := RandomBits.key_law (μ := ownLaw) R h N S.law
    (RandomBits.original_law bits m q h S.law S.independent) z
  have step := Online.Adaptive.raw_request (G z k) (C z k) (hh z) (S.e z)
    (S.fill z) k (fix A 0 z) (S.pad z) (d z).2.2.1 (S.S z)
  erw [Averaging.Sampler.gap, ← step true, ← step false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact RandomBits.attached (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys) generated
    (Meter.OriginalCode.request (location G d z k) (rawDevice G C hh S d A z k))
    (fun b c w ↦ (c (OneKey.Meter.challenge b w)).value)

theorem raw_cipher_gap (z k : Nat) :
    (Single.programs (rawCipher G hh S d A) N z k).gap (Single.game suite z) ≤
      2 * RandomBits.cipherGap (S.S z).keys (S.S z).coins (rawEnc G C hh S d A z k) := by
  have generated := RandomBits.cipher_law (μ := ownLaw) R h N S.law
    (RandomBits.original_law bits m q h S.law S.independent) z
  have step := Online.Adaptive.raw_encrypt (G z k) (C z k) (hh z) (S.e z)
    (S.fill z) k (fix A 0 z) (S.pad z) (d z).2.2.1 (S.S z)
  erw [Averaging.Sampler.gap, ← step true, ← step false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact RandomBits.attached ((S.S z).keys.prod (S.S z).coins) generated
    (Meter.OriginalCode.encrypt (location G d z k) (rawDevice G C hh S d A z k))
    (fun b c w ↦ (Single.Meter.serve c (Single.Meter.challenge b w.1 w.2)).value)

theorem raw_output_gap (z k : Nat) :
    (rawOutput G hh S d A z k).gap (rootGame S m q h z) ≤
      2 * RandomBits.outputGap (S.S z).pairs (S.e z) (rawExpose G C hh S d A z k) := by
  have : IsProbabilityMeasure ((S.S z).pairs.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have generated := Generator.law_both _ _
    (RandomBits.public_law bits m q h S.law S.independent R z)
    (Generator.law_first _ (S.law.pairs z))
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  have eq := Online.Adaptive.raw_root (G z k) (C z k) (hh z) (S.e z) (S.fill z) k (fix A 0 z)
    (S.pad z) (d z).2.2.1 (S.S z)
  erw [Averaging.Sampler.gap, ← eq]
  exact RandomBits.local_output ((S.S z).pairs.map Prod.fst) (S.S z).pairs (S.e z)
    generated (Meter.OriginalCode.output (location G d z k) (rawDevice G C hh S d A z k))

end Raw

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
