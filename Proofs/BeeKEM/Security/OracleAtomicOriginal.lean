module

public import Proofs.BeeKEM.Security.OracleAtomicSamples
public import Proofs.BeeKEM.Security.OracleAtomicRoot

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Atomic

open MeasureTheory
open scoped ENNReal

open Cost (Tick)
open IdealSecret
open Batch.Path (Sources)
open OneKey.Meter (Input)
open Single.Meter (Once serve)

variable {P : Suite} {n : Nat}

namespace Original

variable {W : Type} {h N Q u b : Nat} {D : Raw.Cells P W n h N Q}
    (V : Raw.Machine.Code D)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [MeasurableSpace W] (S : Sources P W)

def Shared (c : Key P) : Prop :=
  Sampled Q h N (Batch.law (Raw.own S n h N) S.pairs S.keys S.coins N)
    (Raw.Machine.queryOne V) c

def Encrypted (c : Cipher P) : Prop :=
  Sampled Q h N (cipherLaw (Raw.own S n h N) S.pairs S.keys S.coins N)
    (Raw.Machine.queryCipher V) c

theorem key_cost {c : Key P} (src : Shared V S c)
    (time : Raw.Machine.OneTime V (u+1) b) : keyCost c b := by
  obtain ⟨a,i,t,_,_,_,rfl⟩ := src
  exact fun y ↦ steps (time a i t y)

theorem cipher_cost {c : Cipher P} (src : Encrypted V S c)
    (time : Raw.Machine.SingleTime V (u+1) b)
    (len : P.SK → Nat) (same : ∀ x y, len x = len y) : cipherCost len c b := by
  obtain ⟨a,i,t,_,_,_,rfl⟩ := src
  exact ⟨fun f ↦ steps (time a i t f),Raw.Machine.queryCipher_legal V a i t len same⟩

def Out (c : Output P n) : Prop :=
  FromRoot (Raw.publicSide S n h N Q) (S.pairs.map Prod.fst) (Raw.Machine.out V) c

theorem out_cost {c : Output P n} (src : Out V S c)
    (time : Raw.Machine.OutTime (Raw.Machine.out V) (u+1) b) : outputCost c b := by
  obtain ⟨x,pk,_,_,rfl⟩ := src
  exact fun _ _ ↦ steps (time _ _)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable [Countable W] [MeasurableSingletonClass W]

theorem key :
    ∃ c, Shared V S c ∧
      ((Raw.nike D).translate (fun C ↦ OneKey.compile C N)).gap
        (OneKey.prob (Raw.own S n h N) S.pairs S.keys S.coins) ≤ keyGap S.pairs S.keys c := by
  rw [Averaging.Sampler.gap, ← Raw.Machine.oneExperiment_law V S true,
    ← Raw.Machine.oneExperiment_law V S false]
  exact fix_key Q h N (Batch.law (Raw.own S n h N) S.pairs S.keys S.coins N)
    S.pairs S.keys (Raw.Machine.queryOne V)

theorem cipher :
    ∃ c, Encrypted V S c ∧
      ((Raw.se D).translate (fun C ↦ Single.compile C N)).gap
        (Single.prob (Raw.own S n h N) S.pairs S.keys S.coins) ≤ cipherGap S.keys S.coins c := by
  have := cipher_prob N (Raw.own S n h N) S.pairs S.keys S.coins
  rw [Averaging.Sampler.gap, ← Raw.Machine.singleExperiment_law V S true,
    ← Raw.Machine.singleExperiment_law V S false]
  exact fix_cipher Q h N (cipherLaw (Raw.own S n h N) S.pairs S.keys S.coins N)
    S.keys S.coins (Raw.Machine.queryCipher V)

theorem output (indep : S.root = (S.pairs.map Prod.fst).prod S.pairs) (e : P.SK ↪ Bits n) :
    ∃ c, Out V S c ∧
      |Batch.Path.diff (Wave.outputGame S.root e (Raw.publicSide S n h N Q)
        (Raw.publicProgram D))| ≤ outputGap S.pairs e c := by
  have : IsProbabilityMeasure (S.pairs.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hfix := fix_output (Raw.publicSide S n h N Q) (S.pairs.map Prod.fst) S.pairs e
    (Raw.Machine.out V)
  rw [indep]
  simpa only [Out, Raw.Machine.out_value] using hfix

end Original

end Proofs.BeeKEM.Security.Oracle.Atomic
