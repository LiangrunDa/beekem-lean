module

public import Proofs.BeeKEM.PPT.Frontier.IntakePrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Intake

open Phase.Private.Window
open Moving (size)

open RandomBits (keySamples cipherSamples programs Program)
open Phase.Learning.Meter (Generator)
open Levels.Meter
open Levels.Family (flexGames)
open Layers (flexKeys flexCipher)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h l s : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {D : Nat → FlexSheets P bits m q h l}
local notation "N" => sizes m q h
local notation "R" => Layers.width l q
local notation "src" => Plain.inputs m q h S.S bits
local notation "ownLaw" => fun z ↦ Flex.own (src z) (bits z) (h z) (N z)
local notation "suite" => flexGames S m q h (Atomic.length P bits)

variable {X : Nat → Type} {G : ∀ z, Generator (X z)} {J : Type} [Fintype J]
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]

theorem Shares.bound {v : ∀ z, Nat → J → X z → Atomic.Key (P z)}
    (ok : Shares s S D G v) (z k : Nat) (hp : 1 ≤ k) (hk : k ≤ q z+2) :
    |∑ d : Fin (2 ^ s z), diff ((flexKeys (D d.val) z k).prob ((suite).nikeGame z))| ≤
      ((N z+1 : Nat) : ℝ) * ∑ j, 2 * RandomBits.keyGap (S.S z).pairs (S.S z).keys
        (RandomBits.compile (G z) (v z k j)) := by
  have : ∀ z, Countable (Plain.Tapes P bits m q h z) := by intro z; infer_instance
  have : ∀ z, MeasurableSingletonClass (Plain.Tapes P bits m q h z) := by intro z; infer_instance
  have fit (d : Nat) : OneKey.Fits (flexKeys (D d)) (fun z ↦ N z+1) :=
    fun z k _ ↦ Trials.allows (D d z k).keys (fun _ _ _ _ ↦ le_rfl)
  have each (d : Nat) := OneKey.sampler_signed suite (K := S.K)
    (fun t ↦ (S.consistent t).pair) (fit d) z k hp
  have generated := RandomBits.key_law (μ := ownLaw) R h (fun z ↦ N z+1) S.law
    (RandomBits.tagged_law bits m q h S.law S.independent) z
  let F (d : Fin (2 ^ s z)) := DerivedCode.request (D d.val z k).places (D d.val z k).device
  let ν := ((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys
  have cap := Merges.attach (F := F) (ok z k hp hk) _ ν generated
  simp only [diff,each]
  rw [← Finset.mul_sum,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ ↑(N z+1))]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (congrArg abs ?_)) cap) (Nat.cast_nonneg _)
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let step := Layers.flex_request (S.S z) (D d.val z k)
  exact congrArg₂ (· - ·) (step true).symm (step false).symm

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
