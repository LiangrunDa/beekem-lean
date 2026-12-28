module

public import Proofs.BeeKEM.PPT.Frontier.LayerSheet

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials)
open Live.Wide.Select.Levels.Meter
open AllowedTargets (combine)
open Oracle

variable {P : Suite} {n m q h L : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

local instance reserveSpace : MeasurableSpace (Plain.Reserve P n m q h) :=
  inferInstance

variable (S : Sources P Unit)

local notation "W" => Plain.supply S n m q h
local notation "N" => Wide.count m q h
local notation "Q" => L*(q+1)

section Flex

variable (D : FlexSheet P n m q h L)

local notation "own" => Flex.own W n h N

theorem flex_request (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw (N+1)).prod
      (OneKey.samples own S.pairs S.keys S.coins (N+1)))).real
      {x | (DerivedCode.request D.places D.device x.1 x.2.1 x.2.2.1
        (OneKey.Meter.challenge (P := P) b x.2.2.2)).value = true} =
      ((Trials.compile D.keys).translate
        (fun C ↦ OneKey.compile C (N+1))).prob (OneKey.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [DerivedCode.request_value]
  let f := D.keys
  exact Trials.run_law ((Position.draw (N+1)).prod
      (OneKey.samples own S.pairs S.keys S.coins (N+1))) f
    (fun r a w l y t ↦ (OneKey.compile (f r a w l) (N+1)).play t.1 y t.2)
    (fun C ↦ OneKey.prob own S.pairs S.keys S.coins (OneKey.compile C (N+1)))
    (fun _ _ _ _ _ ↦ rfl) b

theorem flex_encrypt (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N))).real
      {x | (Single.Meter.serve (DerivedCode.encrypt D.places D.device x.1 x.2.1 x.2.2.1)
        (Single.Meter.challenge (P := P) b x.2.2.2.1 x.2.2.2.2)).value = true} =
      ((Trials.compile D.cipher).translate
        (fun C ↦ Single.compile C N)).prob (Single.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [DerivedCode.encrypt_value]
  let f := D.cipher
  exact Trials.run_law ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N)) f
    (fun r a w l y t ↦ (Single.compile (f r a w l) N).play t.1 y t.2)
    (fun C ↦ Single.prob own S.pairs S.keys S.coins (Single.compile C N))
    (fun _ _ _ _ _ ↦ rfl) b

end Flex

section Raw

variable (D : RawSheet P n m q h L)

local notation "own" => Raw.own W n h N

theorem raw_request (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw N).prod
      (OneKey.samples own S.pairs S.keys S.coins N))).real
      {x | (OriginalCode.request D.places D.device x.1 x.2.1 x.2.2.1
        (OneKey.Meter.challenge (P := P) b x.2.2.2)).value = true} =
      ((Trials.compile D.keys).translate
        (fun C ↦ OneKey.compile C N)).prob (OneKey.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [OriginalCode.request_value]
  let f := D.keys
  exact Trials.run_law ((Position.draw N).prod
      (OneKey.samples own S.pairs S.keys S.coins N)) f
    (fun r a w l y t ↦ (OneKey.compile (f r a w l) N).play t.1 y t.2)
    (fun C ↦ OneKey.prob own S.pairs S.keys S.coins (OneKey.compile C N))
    (fun _ _ _ _ _ ↦ rfl) b

theorem raw_encrypt (b : Bool) :
    ((Averaging.draw Q h).prod ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N))).real
      {x | (Single.Meter.serve (OriginalCode.encrypt D.places D.device x.1 x.2.1 x.2.2.1)
        (Single.Meter.challenge (P := P) b x.2.2.2.1 x.2.2.2.2)).value = true} =
      ((Trials.compile D.cipher).translate
        (fun C ↦ Single.compile C N)).prob (Single.prob own S.pairs S.keys S.coins) b := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  rw [Averaging.Sampler.prob_translate]
  simp only [OriginalCode.encrypt_value]
  let f := D.cipher
  exact Trials.run_law ((Position.draw N).prod
      (Single.samples own S.pairs S.keys S.coins N)) f
    (fun r a w l y t ↦ (Single.compile (f r a w l) N).play t.1 y t.2)
    (fun C ↦ Single.prob own S.pairs S.keys S.coins (Single.compile C N))
    (fun _ _ _ _ _ ↦ rfl) b

theorem raw_root (e : P.SK ↪ Bits n) :
    Raw.Machine.outGame W Q e (OriginalCode.output D.places D.device) =
      (Trials.compile D.output).prob
        (Wave.outputGame S.root e (Raw.side W n h N)) := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  funext b
  let _ : MeasurableSpace (Plain.Reserve P n m q h) := inferInstance
  let law := Batch.Root.outputLaw S.root e b
  let side := Raw.side W n h N
  have : IsProbabilityMeasure law := by unfold law Batch.Root.outputLaw; infer_instance
  have : IsProbabilityMeasure side := by unfold side; infer_instance
  let f := D.output
  let test := fun (j : Fin (L*(q+1))) w (l : Fin h)
    (y : Batch.Root.Output P n × Groups.RootTape P n m q h) ↦ combine f j w l y.1 y.2
  let E := {x : Flex.Machine.Address × Batch.Root.Output P n × Groups.RootTape P n m q h |
    Trials.eval L (q+1) h x.1 (fun j w l ↦ test j w l x.2) = true}
  have swap := (measurePreserving_prodAssoc (Averaging.draw Q h) law side).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id side)).comp
      ((measurePreserving_prodAssoc law (Averaging.draw Q h) side).symm _))
  simp only [Raw.Machine.outGame,Wave.outputGame,OriginalCode.output_value]
  refine (swap.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).trans ?_
  refine (Trials.run_law (law.prod side) f (fun r a w l _ x ↦ f r a w l x.1 x.2)
    (fun d _ ↦ Wave.outputGame S.root e side d b) (fun _ _ _ _ _ ↦ rfl) b).trans ?_
  exact Averaging.Sampler.prob_fix_bit (Trials.compile f) (Wave.outputGame S.root e side) b

end Raw

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
