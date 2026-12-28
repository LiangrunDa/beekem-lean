module

public import Proofs.BeeKEM.PPT.Frontier.LayerLawQuery

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Levels.Family (flexGames rawGames rootGame)
open Oracle
open Phase.Learning.Meter (Generator)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat}

variable (S : Setup P bits)

local notation "N" => sizes m q h
local notation "R" => width L q

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]

local notation "src" => Plain.inputs m q h S.S bits
local notation "len" => Atomic.length P bits

section Flex

variable (D : FlexSheets P bits m q h L)

local notation "ownLaw" => fun z ↦ Flex.own (src z) (bits z) (h z) (N z)
local notation "suite" => flexGames S m q h len

theorem flex_key_gap (z k : Nat) :
    (OneKey.programs (flexKeys D) (fun z ↦ N z+1) z k).gap (OneKey.game suite z) ≤
      2 * RandomBits.keyGap (S.S z).pairs (S.S z).keys (flexShare S D z k) := by
  have generated := RandomBits.key_law (μ := ownLaw) R h (fun z ↦ N z+1) S.law
    (RandomBits.tagged_law bits m q h S.law S.independent) z
  have step := flex_request (S.S z) (D z k)
  erw [Averaging.Sampler.gap, ← step true, ← step false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact RandomBits.attached (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys) generated
    (Levels.Meter.DerivedCode.request (D z k).places (D z k).device)
    (fun b c w ↦ (c (OneKey.Meter.challenge b w)).value)

theorem flex_cipher_gap (z k : Nat) :
    (Single.programs (flexCipher D) N z k).gap (Single.game suite z) ≤
      2 * RandomBits.cipherGap (S.S z).keys (S.S z).coins (flexEnc S D z k) := by
  have generated := RandomBits.cipher_law (μ := ownLaw) R h N S.law
    (RandomBits.tagged_law bits m q h S.law S.independent) z
  have step := flex_encrypt (S.S z) (D z k)
  erw [Averaging.Sampler.gap, ← step true, ← step false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact RandomBits.attached ((S.S z).keys.prod (S.S z).coins) generated
    (Levels.Meter.DerivedCode.encrypt (D z k).places (D z k).device)
    (fun b c w ↦ (Single.Meter.serve c (Single.Meter.challenge b w.1 w.2)).value)

end Flex

section Raw

variable (D : RawSheets P bits m q h L)

local notation "ownLaw" => fun z ↦ Raw.own (src z) (bits z) (h z) (N z)
local notation "suite" => rawGames S m q h len

theorem raw_key_gap (z k : Nat) :
    (OneKey.programs (rawKeys D) N z k).gap (OneKey.game suite z) ≤
      2 * RandomBits.keyGap (S.S z).pairs (S.S z).keys (rawShare S D z k) := by
  have generated := RandomBits.key_law (μ := ownLaw) R h N S.law
    (RandomBits.original_law bits m q h S.law S.independent) z
  have step := raw_request (S.S z) (D z k)
  erw [Averaging.Sampler.gap, ← step true, ← step false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact RandomBits.attached (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys) generated
    (Levels.Meter.OriginalCode.request (D z k).places (D z k).device)
    (fun b c w ↦ (c (OneKey.Meter.challenge b w)).value)

theorem raw_cipher_gap (z k : Nat) :
    (Single.programs (rawCipher D) N z k).gap (Single.game suite z) ≤
      2 * RandomBits.cipherGap (S.S z).keys (S.S z).coins (rawEnc S D z k) := by
  have generated := RandomBits.cipher_law (μ := ownLaw) R h N S.law
    (RandomBits.original_law bits m q h S.law S.independent) z
  have step := raw_encrypt (S.S z) (D z k)
  erw [Averaging.Sampler.gap, ← step true, ← step false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact RandomBits.attached ((S.S z).keys.prod (S.S z).coins) generated
    (Levels.Meter.OriginalCode.encrypt (D z k).places (D z k).device)
    (fun b c w ↦ (Single.Meter.serve c (Single.Meter.challenge b w.1 w.2)).value)

theorem raw_output_gap (z k : Nat) :
    (rawOutput D z k).gap (rootGame S m q h z) ≤
      2 * RandomBits.outputGap (S.S z).pairs (S.e z) (rawExpose S D z k) := by
  have : IsProbabilityMeasure ((S.S z).pairs.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have generated := Generator.law_both _ _
    (RandomBits.public_law bits m q h S.law S.independent R z)
    (Generator.law_first _ (S.law.pairs z))
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  have eq := raw_root (S.S z) (D z k) (S.e z)
  erw [Averaging.Sampler.gap, ← eq]
  exact RandomBits.local_output ((S.S z).pairs.map Prod.fst) (S.S z).pairs (S.e z)
    generated (Levels.Meter.OriginalCode.output (D z k).places (D z k).device)

end Raw

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
