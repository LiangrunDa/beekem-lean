module

public import Proofs.BeeKEM.Security.OracleSingleCostRun

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory Averaging
open Oracle (KeySample KeyProgram keyOracle keyLaw compileKey)
open Oracle.Single.Meter (serve challenge)
open Flex.Machine (Address)

noncomputable def Oracle.Single.Meter.keyProb {P : Suite} {W : Type}
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (ρ : Measure W)
    (kg : Measure (Batch.Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)
    (A : KeyProgram P W) (b : Bool) : ℝ :=
  (keyLaw ρ kg dk enc A.width).real {t | A.play b t = true}

namespace Raw.Machine

variable {P : Suite} {W : Type} {n h N Q : Nat} {D : Cells P W n h N Q} (V : Code D)

def keyExperiment (b : Bool) (x : Address × KeySample P (Private P W n h N) N) : Bool :=
  (queryKeys V x.1 x.2.1.1 x.2.1.2 (keyOracle x.2.2.1 x.2.2.2 b)).value.2

def singleExperiment (b : Bool)
    (x : Address × Nat × Oracle.Single.Sample P (Private P W n h N) N) : Bool :=
  (serve (queryCipher V x.1 x.2.1 x.2.2.1)
    (challenge (P := P) b x.2.2.2.1 x.2.2.2.2)).value

theorem keyExperiment_value (b : Bool) (x : Address × KeySample P (Private P W n h N) N) :
    keyExperiment V b x =
      execute D x.1 (fun C i ↦ (compileKey (C.nike i)).play b x.2) := by
  rw [keyExperiment, queryKeys_value, execute]
  cases Flex.Machine.target Q h x.1 <;> rfl

theorem singleExperiment_value (b : Bool)
    (x : Address × Nat × Oracle.Single.Sample P (Private P W n h N) N) :
    singleExperiment V b x =
      execute D x.1 (fun C i ↦ (Oracle.Single.compile (C.se i) N).play x.2.1 b x.2.2) :=
  queryCipher_value V x.1 x.2.1 b x.2.2

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (S : Batch.Path.Sources P W)

theorem keyExperiment_law (b : Bool) :
    ((draw Q h).prod (keyLaw (own S n h N) S.pairs S.keys S.coins N)).real
      {x | keyExperiment V b x = true} =
      ((nike D).translate compileKey).prob
        (Oracle.Single.Meter.keyProb (own S n h N) S.pairs S.keys S.coins) b := by
  have : IsProbabilityMeasure (keyLaw (own S n h N) S.pairs S.keys S.coins N) := by
    unfold keyLaw
    infer_instance
  rw [Sampler.prob_translate]
  simp only [keyExperiment_value]
  exact trial_law (D := D) (keyLaw (own S n h N) S.pairs S.keys S.coins N)
    (fun C i w t ↦ (compileKey (C.nike i)).play w t)
    Delivery.nike (fun C ↦ Oracle.Single.Meter.keyProb (own S n h N) S.pairs S.keys S.coins
      (compileKey C)) (fun _ _ _ ↦ rfl) b

theorem singleExperiment_law (b : Bool) :
    ((draw Q h).prod ((Position.draw N).prod
      (Oracle.Single.samples (own S n h N) S.pairs S.keys S.coins N))).real
      {x | singleExperiment V b x = true} =
      ((Raw.se D).translate (fun C ↦ Oracle.Single.compile C N)).prob
        (Oracle.Single.prob (own S n h N) S.pairs S.keys S.coins) b := by
  rw [Sampler.prob_translate]
  simp only [singleExperiment_value]
  exact trial_law (D := D) ((Position.draw N).prod
      (Oracle.Single.samples (own S n h N) S.pairs S.keys S.coins N))
    (fun C i w t ↦ (Oracle.Single.compile (C.se i) N).play t.1 w t.2)
    Delivery.se (fun C ↦ Oracle.Single.prob (own S n h N) S.pairs S.keys S.coins
      (Oracle.Single.compile C N)) (fun _ _ _ ↦ rfl) b

end Raw.Machine

namespace Flex.Machine

variable {P : Suite} {W : Type} {n h N Q : Nat} {D : Cells P W n h N Q} (V : Code D)

def keyExperiment (b : Bool) (x : Address × KeySample P (Private P W n h N) (N+1)) : Bool :=
  (queryKeys V x.1 x.2.1.1 x.2.1.2 (keyOracle x.2.2.1 x.2.2.2 b)).value.2

def singleExperiment (b : Bool)
    (x : Address × Nat × Oracle.Single.Sample P (Private P W n h N) N) : Bool :=
  (serve (queryCipher V x.1 x.2.1 x.2.2.1)
    (challenge (P := P) b x.2.2.2.1 x.2.2.2.2)).value

theorem keyExperiment_value (b : Bool) (x : Address × KeySample P (Private P W n h N) (N+1)) :
    keyExperiment V b x =
      execute D x.1 (fun C i ↦ (compileKey (C.nike i)).play b x.2) := by
  rw [keyExperiment, queryKeys_value, execute]
  cases Flex.Machine.target Q h x.1 <;> rfl

theorem singleExperiment_value (b : Bool)
    (x : Address × Nat × Oracle.Single.Sample P (Private P W n h N) N) :
    singleExperiment V b x =
      execute D x.1 (fun C i ↦ (Oracle.Single.compile (C.se i) N).play x.2.1 b x.2.2) :=
  queryCipher_value V x.1 x.2.1 b x.2.2

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (S : Batch.Path.Sources P W)

theorem keyExperiment_law (b : Bool) :
    ((draw Q h).prod (keyLaw (own S n h N) S.pairs S.keys S.coins (N+1))).real
      {x | keyExperiment V b x = true} =
      ((nike D).translate compileKey).prob
        (Oracle.Single.Meter.keyProb (own S n h N) S.pairs S.keys S.coins) b := by
  have : IsProbabilityMeasure (keyLaw (own S n h N) S.pairs S.keys S.coins (N+1)) := by
    unfold keyLaw
    infer_instance
  rw [Sampler.prob_translate]
  simp only [keyExperiment_value]
  exact trial_law (D := D) (keyLaw (own S n h N) S.pairs S.keys S.coins (N+1))
    (fun C i w t ↦ (compileKey (C.nike i)).play w t)
    Delivery.nike (fun C ↦ Oracle.Single.Meter.keyProb (own S n h N) S.pairs S.keys S.coins
      (compileKey C)) (fun _ _ _ ↦ rfl) b

theorem singleExperiment_law (b : Bool) :
    ((draw Q h).prod ((Position.draw N).prod
      (Oracle.Single.samples (own S n h N) S.pairs S.keys S.coins N))).real
      {x | singleExperiment V b x = true} =
      ((Flex.se D).translate (fun C ↦ Oracle.Single.compile C N)).prob
        (Oracle.Single.prob (own S n h N) S.pairs S.keys S.coins) b := by
  rw [Sampler.prob_translate]
  simp only [singleExperiment_value]
  exact trial_law (D := D) ((Position.draw N).prod
      (Oracle.Single.samples (own S n h N) S.pairs S.keys S.coins N))
    (fun C i w t ↦ (Oracle.Single.compile (C.se i) N).play t.1 w t.2)
    Delivery.se (fun C ↦ Oracle.Single.prob (own S n h N) S.pairs S.keys S.coins
      (Oracle.Single.compile C N)) (fun _ _ _ ↦ rfl) b

end Flex.Machine

end Proofs.BeeKEM.Security
