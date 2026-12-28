module

public import Proofs.BeeKEM.Security.OracleRandomBitsOriginal

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.Meter (Fair Primitive)
open Batch.Path (Sources)

variable {P : Nat → Suite} {bits m q h N Q : Nat → Nat}

open Live.Wide.Select.Common

namespace Original

variable {D : Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q}
    {T : Primitive P} (V : Compile.Original.Devices D)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (law : T.Law S)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (len : ∀ z, (P z).SK → Nat)

include law root

local notation "src" => Plain.inputs m q h S bits
local notation "ownLaw" => fun z ↦ Raw.own (src z) (bits z) (h z) (sizes m q h z)
local notation "suite" => Raw.batch src bits h (sizes m q h) len

theorem key_bound (z k : Nat) :
    (OneKey.programs (Direct.left D) (sizes m q h) z k).gap (OneKey.game suite z) ≤
      2 * keyGap (S z).pairs (S z).keys (shared T V z k) := by
  have generated := key_law (μ := ownLaw) Q h (sizes m q h) law
    (original_law bits m q h law root) z
  erw [Averaging.Sampler.gap,← Raw.Machine.oneExperiment_law (V z k) (src z) true,
    ← Raw.Machine.oneExperiment_law (V z k) (src z) false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact attached (((S z).pairs.prod (S z).pairs).prod (S z).keys)
    generated (Raw.Machine.queryOne (V z k))
    (fun b c w ↦ (c (OneKey.Meter.challenge b w)).value)

theorem cipher_bound (z k : Nat) :
    (Single.programs (Direct.right D) (sizes m q h) z k).gap (Single.game suite z) ≤
      2 * cipherGap (S z).keys (S z).coins (encrypted T V z k) := by
  have generated := cipher_law (μ := ownLaw) Q h (sizes m q h) law
    (original_law bits m q h law root) z
  erw [Averaging.Sampler.gap,← Raw.Machine.singleExperiment_law (V z k) (src z) true,
    ← Raw.Machine.singleExperiment_law (V z k) (src z) false]
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  exact attached ((S z).keys.prod (S z).coins) generated (Raw.Machine.queryCipher (V z k))
    (fun b c w ↦ (Single.Meter.serve c (Single.Meter.challenge b w.1 w.2)).value)

theorem output_bound (e : ∀ z, (P z).SK ↪ Bits (bits z)) (z k : Nat) :
    |Batch.Path.diff (Wave.outputGame (S z).root (e z)
      (Raw.publicSide (src z) (bits z) (h z) (sizes m q h z) (Q z)) (Direct.terminal D z k))| ≤
      2 * outputGap (S z).pairs (e z) (exposed T V z k) := by
  have : IsProbabilityMeasure ((S z).pairs.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have generated := Generator.law_both _ _ (public_law bits m q h law root Q z)
    (Generator.law_first _ (law.pairs z))
  have : Countable (Plain.Tapes P bits m q h z) := inferInstance
  have : MeasurableSingletonClass (Plain.Tapes P bits m q h z) := inferInstance
  have ok := local_output ((S z).pairs.map Prod.fst) (S z).pairs (e z) generated (Raw.Machine.out (V z k))
  rw [root]
  simp only [Raw.Machine.out_value] at ok
  exact ok

end Original

end Proofs.BeeKEM.Security.Oracle.RandomBits
