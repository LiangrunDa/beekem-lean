module

public import Proofs.BeeKEM.Security.OracleAtomicSamples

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

namespace Tagged

variable {W : Type} {h N Q u b : Nat} {D : Flex.Cells P W n h N Q}
    (V : Flex.Machine.Code D)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [MeasurableSpace W] (S : Sources P W)

def Shared (c : Key P) : Prop :=
  Sampled Q h (N+1) (Batch.law (Flex.own S n h N) S.pairs S.keys S.coins (N+1))
    (Flex.Machine.queryOne V) c

def Encrypted (c : Cipher P) : Prop :=
  Sampled Q h N (cipherLaw (Flex.own S n h N) S.pairs S.keys S.coins N)
    (Flex.Machine.queryCipher V) c

theorem key_cost {c : Key P} (src : Shared V S c)
    (time : Flex.Machine.OneTime V (u+1) b) : keyCost c b := by
  obtain ⟨a,i,t,_,_,_,rfl⟩ := src
  exact fun y ↦ steps (time a i t y)

theorem cipher_cost {c : Cipher P} (src : Encrypted V S c)
    (time : Flex.Machine.SingleTime V (u+1) b)
    (len : P.SK → Nat) (same : ∀ x y, len x = len y) : cipherCost len c b := by
  obtain ⟨a,i,t,_,_,_,rfl⟩ := src
  exact ⟨fun f ↦ steps (time a i t f),Flex.Machine.queryCipher_legal V a i t len same⟩

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable [Countable W] [MeasurableSingletonClass W]

theorem key :
    ∃ c, Shared V S c ∧
      ((Flex.nike D).translate (fun C ↦ OneKey.compile C (N+1))).gap
        (OneKey.prob (Flex.own S n h N) S.pairs S.keys S.coins) ≤ keyGap S.pairs S.keys c := by
  rw [Averaging.Sampler.gap, ← Flex.Machine.oneExperiment_law V S true,
    ← Flex.Machine.oneExperiment_law V S false]
  exact fix_key Q h (N+1) (Batch.law (Flex.own S n h N) S.pairs S.keys S.coins (N+1))
    S.pairs S.keys (Flex.Machine.queryOne V)

theorem cipher :
    ∃ c, Encrypted V S c ∧
      ((Flex.se D).translate (fun C ↦ Single.compile C N)).gap
        (Single.prob (Flex.own S n h N) S.pairs S.keys S.coins) ≤ cipherGap S.keys S.coins c := by
  have := cipher_prob N (Flex.own S n h N) S.pairs S.keys S.coins
  rw [Averaging.Sampler.gap, ← Flex.Machine.singleExperiment_law V S true,
    ← Flex.Machine.singleExperiment_law V S false]
  exact fix_cipher Q h N (cipherLaw (Flex.own S n h N) S.pairs S.keys S.coins N)
    S.keys S.coins (Flex.Machine.queryCipher V)

end Tagged

end Proofs.BeeKEM.Security.Oracle.Atomic
