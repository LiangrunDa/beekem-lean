module

public import Proofs.BeeKEM.PPT.Frontier.LayerBatch
public import Proofs.BeeKEM.PPT.Frontier.LayerLaw
public import Proofs.BeeKEM.Security.SelectLevelsBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Meter (Place source)
open Live.Wide.Select.Levels.Meter
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open scoped ENNReal

namespace Layers

open Levels.Family (cut flexGames rawGames rootGame restore_keys restore_enc add_small)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)

theorem doubled {q : Nat → Nat} {u v : Amount}
    (small : WindowSmall q u) (le : ∀ z k, v z k ≤ 2 * u z k) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (cut q v z k)) := by
  obtain ⟨ε,hs,bound⟩ := small
  refine ⟨_,hs.add hs,fun z k hk ↦ ?_⟩
  have h := bound z _ (clipped_pos q z hk) (clipped_le q z k)
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  exact (le z _).trans (by rw [two_mul]; exact add_le_add h h)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

local notation "msg" => Atomic.length P bits

noncomputable def flexGain (S : Setup P bits) (D : FlexSheets P bits m q h L) : Amount :=
  fun z k ↦ diff ((flexKeys D z k).prob ((flexGames S m q h msg).nikeGame z)) +
    diff ((flexCipher D z k).prob ((flexGames S m q h msg).encryptionGame z))

noncomputable def rawGain (S : Setup P bits) (D : RawSheets P bits m q h L) : Amount :=
  fun z k ↦ diff ((rawKeys D z k).prob ((rawGames S m q h msg).nikeGame z)) +
    diff ((rawCipher D z k).prob ((rawGames S m q h msg).encryptionGame z)) +
    diff ((rawOutput D z k).prob (rootGame S m q h z))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r : Nat → Nat} {S : Setup P bits} {W : Wire P}
local notation "H" => Varying.height q
local notation "N" => sizes m q H

theorem FlexBody.small {D : FlexSheets P bits m q H L} (ok : FlexBody S W D)
    (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W) :
    UniformSmall (magnitude (cut q (flexGain S D))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have : ∀ z, Countable (Plain.Tapes P bits m q H z) := by intro z; infer_instance
  have : ∀ z, MeasurableSingletonClass (Plain.Tapes P bits m q H z) := by intro z; infer_instance
  have pn := bounded p.size.size
  have sk := doubled (key_windows p.size p.good hk ok.1) (flex_key_gap S D)
  have sc := doubled (cipher_windows p.size p.good se ok.2) (flex_cipher_gap S D)
  have fitK : OneKey.Fits (cut q (flexKeys D)) (fun z ↦ N z + 1) :=
    fun z k _ ↦ Trials.allows (D z (clipped q z k)).keys (fun _ _ _ _ ↦ le_rfl)
  have fitC : Single.Fits (cut q (flexCipher D)) N :=
    fun z k _ ↦ Trials.allows (D z (clipped q z k)).cipher (fun _ _ _ _ ↦ le_rfl)
  have keys := restore_keys (flexGames S m q H msg) q S.K (fun z ↦ (S.consistent z).pair)
    (flexKeys D) (pn.add (PolyBound.const 1)) fitK sk
  have cipher := restore_enc (flexGames S m q H msg) q (flexCipher D) pn fitC sc
  exact add_small keys cipher

theorem RawBody.small {D : RawSheets P bits m q H L} (ok : RawBody S W D)
    (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W) :
    UniformSmall (magnitude (cut q (rawGain S D))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have : ∀ z, Countable (Plain.Tapes P bits m q H z) := by intro z; infer_instance
  have : ∀ z, MeasurableSingletonClass (Plain.Tapes P bits m q H z) := by intro z; infer_instance
  have pn := bounded p.size.size
  have sk := doubled (key_windows p.size p.good hk ok.1) (raw_key_gap S D)
  have sc := doubled (cipher_windows p.size p.good se ok.2.1) (raw_cipher_gap S D)
  have so := doubled (root_windows p.size p.good out ok.2.2) (raw_output_gap S D)
  have fitK : OneKey.Fits (cut q (rawKeys D)) (N) :=
    fun z k _ ↦ Trials.allows (D z (clipped q z k)).keys (fun _ _ _ _ ↦ le_rfl)
  have fitC : Single.Fits (cut q (rawCipher D)) N :=
    fun z k _ ↦ Trials.allows (D z (clipped q z k)).cipher (fun _ _ _ _ ↦ le_rfl)
  have keys := restore_keys (rawGames S m q H msg) q S.K (fun z ↦ (S.consistent z).pair)
    (rawKeys D) pn fitK sk
  have cipher := restore_enc (rawGames S m q H msg) q (rawCipher D) pn fitC sc
  exact add_small (add_small keys cipher) so

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
