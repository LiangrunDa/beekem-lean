module

public import Proofs.BeeKEM.Security.SelectLevelsFoldViews
public import Proofs.BeeKEM.Security.SelectLevelsQueryLaw
public import Proofs.BeeKEM.Security.SelectLevelsCodeLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

open Cost (Tick)
open Select.Meter.Actor (Tagged fixed_fits)
open Select.Common.Compile (Checker)
open AllowedTargets (combine)
variable {L p u : Nat} {σ : Type}

variable (G : Jobs m q L) (c : Checks G.toListing)
    (hh : 0 < h) (enc : P.DK → Bits n) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Tagged P m n q σ) (B : Select.Meter.Actor.Code P m n σ)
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
      {x | (Levels.Meter.DerivedCode.request J V x.1 x.2.1 x.2.2.1
        (OneKey.Meter.challenge (P := P) b x.2.2.2)).value = true} =
      ((Trials.compile (G.flexKeys hh enc fill k (Select.Meter.Actor.select A) pad i)).translate
        (fun C ↦ OneKey.compile C (N+1))).prob (OneKey.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [Levels.Meter.DerivedCode.request_value]
  let f := G.flexKeys hh enc fill k (Select.Meter.Actor.select A) pad i
  exact Trials.run_law ((Position.draw (N+1)).prod
      (OneKey.samples own S.pairs S.keys S.coins (N+1))) f
    (fun r a w l y t ↦ (OneKey.compile (f r a w l) (N+1)).play t.1 y t.2)
    (fun C ↦ OneKey.prob own S.pairs S.keys S.coins (OneKey.compile C (N+1)))
    (fun _ _ _ _ _ ↦ rfl) b

theorem flex_encrypt (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N))).real
      {x | (Single.Meter.serve (Levels.Meter.DerivedCode.encrypt J V x.1 x.2.1 x.2.2.1)
        (Single.Meter.challenge (P := P) b x.2.2.2.1 x.2.2.2.2)).value = true} =
      ((Trials.compile (G.flexCipher hh enc fill k (Select.Meter.Actor.select A) pad i)).translate
        (fun C ↦ Single.compile C N)).prob (Single.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [Levels.Meter.DerivedCode.encrypt_value]
  let f := G.flexCipher hh enc fill k (Select.Meter.Actor.select A) pad i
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
      {x | (Levels.Meter.OriginalCode.request J V x.1 x.2.1 x.2.2.1
        (OneKey.Meter.challenge (P := P) b x.2.2.2)).value = true} =
      ((Trials.compile (G.rawKeys hh e fill k (B.player (q+1)) pad i)).translate
        (fun C ↦ OneKey.compile C N)).prob (OneKey.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [Levels.Meter.OriginalCode.request_value]
  let f := G.rawKeys hh e fill k (B.player (q+1)) pad i
  exact Trials.run_law ((Position.draw N).prod
      (OneKey.samples own S.pairs S.keys S.coins N)) f
    (fun r a w l y t ↦ (OneKey.compile (f r a w l) N).play t.1 y t.2)
    (fun C ↦ OneKey.prob own S.pairs S.keys S.coins (OneKey.compile C N))
    (fun _ _ _ _ _ ↦ rfl) b

theorem raw_encrypt (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N))).real
      {x | (Single.Meter.serve (Levels.Meter.OriginalCode.encrypt J V x.1 x.2.1 x.2.2.1)
        (Single.Meter.challenge (P := P) b x.2.2.2.1 x.2.2.2.2)).value = true} =
      ((Trials.compile (G.rawCipher hh e fill k (B.player (q+1)) pad i)).translate
        (fun C ↦ Single.compile C N)).prob (Single.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [Levels.Meter.OriginalCode.encrypt_value]
  let f := G.rawCipher hh e fill k (B.player (q+1)) pad i
  exact Trials.run_law ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N)) f
    (fun r a w l y t ↦ (Single.compile (f r a w l) N).play t.1 y t.2)
    (fun C ↦ Single.prob own S.pairs S.keys S.coins (Single.compile C N))
    (fun _ _ _ _ _ ↦ rfl) b

theorem raw_root :
    Raw.Machine.outGame W Q e (Levels.Meter.OriginalCode.output J V) =
      (Trials.compile (G.rawOutput hh e fill k (B.player (q+1)) pad i)).prob
        (Wave.outputGame S.root e (Raw.side W n h N)) := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  funext b
  let _ : MeasurableSpace (Plain.Reserve P n m q h) := inferInstance
  let law := Batch.Root.outputLaw S.root e b
  let side := Raw.side W n h N
  have : IsProbabilityMeasure law := by unfold law Batch.Root.outputLaw; infer_instance
  have : IsProbabilityMeasure side := by unfold side; infer_instance
  let f := G.rawOutput hh e fill k (B.player (q+1)) pad i
  let test := fun (j : Fin (L*(i.val+1))) w (l : Fin h)
    (y : Batch.Root.Output P n × Groups.RootTape P n m q h) ↦ combine f j w l y.1 y.2
  let E := {x : Flex.Machine.Address × Batch.Root.Output P n × Groups.RootTape P n m q h | Trials.eval L (i.val+1) h x.1 (fun j w l ↦ test j w l x.2) = true}
  have swap := (measurePreserving_prodAssoc (Averaging.draw Q h) law side).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id side)).comp
      ((measurePreserving_prodAssoc law (Averaging.draw Q h) side).symm _))
  simp only [Raw.Machine.outGame,Wave.outputGame,Levels.Meter.OriginalCode.output_value]
  refine (swap.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).trans ?_
  refine (Trials.run_law (law.prod side) f (fun r a w l _ x ↦ f r a w l x.1 x.2)
    (fun d _ ↦ Wave.outputGame S.root e side d b) (fun _ _ _ _ _ ↦ rfl) b).trans ?_
  exact Averaging.Sampler.prob_fix_bit (Trials.compile f) (Wave.outputGame S.root e side) b

end Raw

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
