module

public import Proofs.BeeKEM.Security.SelectLevelsMenu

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
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

variable {G : Plans m q L} {C : Classifiers G} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {d : Target.Selectors m q} {T : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
section

variable {W : Nat → Type} [∀ z, MeasurableSpace (W z)]
    [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    {r : Nat → Nat} (E : Batch.Sources P W)

theorem restore_keys (q : Nat → Nat) (K : ∀ z, Keys (P z))
    (pair : ∀ z, ∀ᵐ a ∂E.pairs z, (K z).sk a.1 = a.2)
    (B : Batch.NikePrograms P W) (pr : PolyBound r)
    (fit : OneKey.Fits (cut q B) r)
    (small : UniformSmall (fun z k ↦ ENNReal.ofReal
      (cut q (fun x l ↦ (OneKey.programs B r x l).gap (OneKey.game E x)) z k))) :
    UniformSmall (magnitude fun z k ↦ diff ((B z (clipped q z k)).prob (E.nikeGame z))) :=
  OneKey.small E pair pr fit small

omit [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK] in
theorem restore_enc (q : Nat → Nat) (B : Batch.SePrograms P W) (pr : PolyBound r)
    (fit : Single.Fits (cut q B) r)
    (small : UniformSmall (fun z k ↦ ENNReal.ofReal
      (cut q (fun x l ↦ (Single.programs B r x l).gap (Single.game E x)) z k))) :
    UniformSmall (magnitude fun z k ↦ diff ((B z (clipped q z k)).prob (E.encryptionGame z))) :=
  Single.small E pr fit small

end

local notation "N" => sizes m q h
local notation "R" => sites L d

local notation "len" => Atomic.length P bits

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pl : PolyBound L) (ok : S.Fast) (price : Cheap C)

include pm pq ph pl ok price

theorem flex_batch (active : FlexFast T) (sec : Checks S q (flexMenu G C hh S d T)) :
    UniformSmall (magnitude (fun z k ↦
      diff ((flexKeys G hh S d T z (clipped q z k)).prob ((flexGames S m q h len).nikeGame z)))) ∧
    UniformSmall (magnitude (fun z k ↦
      diff ((flexCipher G hh S d T z (clipped q z k)).prob
        ((flexGames S m q h len).encryptionGame z)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have : ∀ z, Countable (Plain.Tapes P bits m q h z) := by intro z; infer_instance
  have : ∀ z, MeasurableSingletonClass (Plain.Tapes P bits m q h z) := by intro z; infer_instance
  have pn := sizes_poly pm pq ph
  obtain ⟨ka,ca⟩ := flex_fast hh d pm pq ph pl ok price active
  obtain ⟨smallH,smallE⟩ := Checks.small pq ok (preload_poly d pm pq ph pl ok active.1)
    sec ka ca (flex_key_gap G C hh S d T) (flex_cipher_gap G C hh S d T)
  let keys : Batch.NikePrograms P (FlexCoins P bits m q h) := cut q (flexKeys G hh S d T)
  let cipher : Batch.SePrograms P (FlexCoins P bits m q h) := cut q (flexCipher G hh S d T)
  have fitH : OneKey.Fits keys (fun z ↦ N z + 1) := by
    intro z k _
    exact Trials.allows ((G z (clipped q z k)).flexKeys (hh z) (S.enc z) (S.fill z)
      (clipped q z k) (flexPlayer T 0 z) (S.pad z) (d z).2.2.1) (fun _ _ _ _ ↦ le_rfl)
  have fitE : Single.Fits cipher N := by
    intro z k _
    exact Trials.allows ((G z (clipped q z k)).flexCipher (hh z) (S.enc z) (S.fill z)
      (clipped q z k) (flexPlayer T 0 z) (S.pad z) (d z).2.2.1) (fun _ _ _ _ ↦ le_rfl)
  exact ⟨restore_keys (flexGames S m q h len) q S.K (fun z ↦ (S.consistent z).pair)
      (flexKeys G hh S d T) (pn.add (PolyBound.const 1)) fitH smallH,
    restore_enc (flexGames S m q h len) q (flexCipher G hh S d T) pn fitE smallE⟩

theorem raw_batch (active : RawFast q A) (sec : Checks S q (rawMenu G C hh S d A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (rawRoot G C hh S d A)) :
    UniformSmall (magnitude (fun z k ↦
      diff ((rawKeys G hh S d A z (clipped q z k)).prob ((rawGames S m q h len).nikeGame z)))) ∧
    UniformSmall (magnitude (fun z k ↦
      diff ((rawCipher G hh S d A z (clipped q z k)).prob
        ((rawGames S m q h len).encryptionGame z)))) ∧
    UniformSmall (magnitude (fun z k ↦
      diff ((rawOutput G hh S d A z (clipped q z k)).prob (rootGame S m q h z)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have : ∀ z, Countable (Plain.Tapes P bits m q h z) := by intro z; infer_instance
  have : ∀ z, MeasurableSingletonClass (Plain.Tapes P bits m q h z) := by intro z; infer_instance
  have pn := sizes_poly pm pq ph
  obtain ⟨ka,ca,oa⟩ := raw_fast hh d pm pq ph pl ok price active
  have cheap := preload_poly d pm pq ph pl ok active.1
  obtain ⟨smallH,smallE⟩ := Checks.small pq ok cheap sec ka ca
    (raw_key_gap G C hh S d A) (raw_cipher_gap G C hh S d A)
  let keys : Batch.NikePrograms P (RawCoins P bits m q h) := cut q (rawKeys G hh S d A)
  let cipher : Batch.SePrograms P (RawCoins P bits m q h) := cut q (rawCipher G hh S d A)
  have fitH : OneKey.Fits keys N := by
    intro z k _
    exact Trials.allows ((G z (clipped q z k)).rawKeys (hh z) (S.e z) (S.fill z)
      (clipped q z k) (rawPlayer q A 0 z) (S.pad z) (d z).2.2.1) (fun _ _ _ _ ↦ le_rfl)
  have fitE : Single.Fits cipher N := by
    intro z k _
    exact Trials.allows ((G z (clipped q z k)).rawCipher (hh z) (S.e z) (S.fill z)
      (clipped q z k) (rawPlayer q A 0 z) (S.pad z) (d z).2.2.1) (fun _ _ _ _ ↦ le_rfl)
  exact ⟨restore_keys (rawGames S m q h len) q S.K (fun z ↦ (S.consistent z).pair)
      (rawKeys G hh S d A) pn fitH smallH, restore_enc (rawGames S m q h len) q (rawCipher G hh S d A) pn fitE smallE,
    output_small pq ok cheap out oa (raw_output_gap G C hh S d A)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
