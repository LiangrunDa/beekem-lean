module

public import Proofs.BeeKEM.Security.SelectLevelsDerivedQuery
public import Proofs.BeeKEM.Security.SelectLevelsOriginalQuery
public import Proofs.BeeKEM.Security.OracleRandomBitsAttach

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Select.Meter (Classifier)
open Select.Meter.Actor (Code Tagged fixed fixed_fits select)
open Select.Common.Compile (Checker)
open AllowedTargets (combine)
open Flex.Machine (target answer)
open Wave.Machine (receive)

variable {L p u : Nat} {σ : Type}

variable (G : Groups m q L) (c : Classifier G.part) (hh : 0 < h)
    (enc : P.DK → Bits n) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Tagged P m n q σ) (B : Code P m n σ)
    (pad : Bits n) (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

local instance reserveSpace : MeasurableSpace (Plain.Reserve P n m q h) :=
  inferInstance

variable (S : Sources P Unit)

local notation "W" => Plain.supply S n m q h
local notation "N" => count m q h
local notation "Q" => L*(i.val+1)
local notation "J" => places G i

open Oracle

section Flex

local notation "V" => flexViews G c hh enc fill k A pad i
local notation "own" => Flex.own W n h N

theorem flex_request (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw (N+1)).prod
      (OneKey.samples own S.pairs S.keys S.coins (N+1)))).real
      {x | (DerivedCode.request J V x.1 x.2.1 x.2.2.1
        (OneKey.Meter.challenge (P := P) b x.2.2.2)).value = true} =
      ((Trials.compile (G.flexKeys hh enc fill k (select A) pad i)).translate
        (fun C ↦ OneKey.compile C (N+1))).prob (OneKey.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [DerivedCode.request_value]
  let f := G.flexKeys hh enc fill k (select A) pad i
  exact Trials.run_law ((Position.draw (N+1)).prod
      (OneKey.samples own S.pairs S.keys S.coins (N+1))) f
    (fun r a w l y t ↦ (OneKey.compile (f r a w l) (N+1)).play t.1 y t.2)
    (fun C ↦ OneKey.prob own S.pairs S.keys S.coins (OneKey.compile C (N+1)))
    (fun _ _ _ _ _ ↦ rfl) b

theorem flex_encrypt (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N))).real
      {x | (Single.Meter.serve (DerivedCode.encrypt J V x.1 x.2.1 x.2.2.1)
        (Single.Meter.challenge (P := P) b x.2.2.2.1 x.2.2.2.2)).value = true} =
      ((Trials.compile (G.flexCipher hh enc fill k (select A) pad i)).translate
        (fun C ↦ Single.compile C N)).prob (Single.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [DerivedCode.encrypt_value]
  let f := G.flexCipher hh enc fill k (select A) pad i
  exact Trials.run_law ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N)) f
    (fun r a w l y t ↦ (Single.compile (f r a w l) N).play t.1 y t.2)
    (fun C ↦ Single.prob own S.pairs S.keys S.coins (Single.compile C N))
    (fun _ _ _ _ _ ↦ rfl) b

end Flex

section Raw

local notation "V" => rawViews G c hh e fill k B pad i
local notation "own" => Raw.own W n h N

theorem raw_request (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw N).prod
      (OneKey.samples own S.pairs S.keys S.coins N))).real
      {x | (OriginalCode.request J V x.1 x.2.1 x.2.2.1
        (OneKey.Meter.challenge (P := P) b x.2.2.2)).value = true} =
      ((Trials.compile (G.rawKeys hh e fill k (B.player (q+1)) pad i)).translate
        (fun C ↦ OneKey.compile C N)).prob (OneKey.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [OriginalCode.request_value]
  let f := G.rawKeys hh e fill k (B.player (q+1)) pad i
  exact Trials.run_law ((Position.draw N).prod
      (OneKey.samples own S.pairs S.keys S.coins N)) f
    (fun r a w l y t ↦ (OneKey.compile (f r a w l) N).play t.1 y t.2)
    (fun C ↦ OneKey.prob own S.pairs S.keys S.coins (OneKey.compile C N))
    (fun _ _ _ _ _ ↦ rfl) b

theorem raw_encrypt (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N))).real
      {x | (Single.Meter.serve (OriginalCode.encrypt J V x.1 x.2.1 x.2.2.1)
        (Single.Meter.challenge (P := P) b x.2.2.2.1 x.2.2.2.2)).value = true} =
      ((Trials.compile (G.rawCipher hh e fill k (B.player (q+1)) pad i)).translate
        (fun C ↦ Single.compile C N)).prob (Single.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [OriginalCode.encrypt_value]
  let f := G.rawCipher hh e fill k (B.player (q+1)) pad i
  exact Trials.run_law ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N)) f
    (fun r a w l y t ↦ (Single.compile (f r a w l) N).play t.1 y t.2)
    (fun C ↦ Single.prob own S.pairs S.keys S.coins (Single.compile C N))
    (fun _ _ _ _ _ ↦ rfl) b

end Raw

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
