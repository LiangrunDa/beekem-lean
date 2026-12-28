module

public import Proofs.BeeKEM.Security.OracleAtomicGame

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

open Flex.Machine (Address)
open Averaging (draw)

variable {X : Type} [MeasurableSpace X] {A : Type}

def Sampled (Q h r : Nat) (μ : Measure X) (F : Address → Nat → X → A) (c : A) : Prop :=
  ∃ a i t, draw Q h {a} ≠ 0 ∧ Position.draw r {i} ≠ 0 ∧ μ {t} ≠ 0 ∧ c = F a i t

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
section Probability

variable (r : Nat) (μ : Measure X) [IsProbabilityMeasure μ]

theorem cipher_prob (kg : Measure (Batch.Pair P)) [IsProbabilityMeasure kg]
    (dk : Measure P.DK) [IsProbabilityMeasure dk] (coins : Measure P.Coins)
    [IsProbabilityMeasure coins] : IsProbabilityMeasure (cipherLaw μ kg dk coins r) := by
  have : IsProbabilityMeasure (kg.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  unfold cipherLaw
  infer_instance

end Probability

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable [Countable X] [MeasurableSingletonClass X]
    (Q h r : Nat) (μ : Measure X) [IsProbabilityMeasure μ]

omit [MeasurableSpace P.Coins] [Countable P.Coins] [MeasurableSingletonClass P.Coins] in
theorem fix_key (kg : Measure (Batch.Pair P)) [IsProbabilityMeasure kg]
    (dk : Measure P.DK) [IsProbabilityMeasure dk]
    (F : Address → Nat → X → Key P) :
    ∃ c, Sampled Q h r μ F c ∧
      gap ((draw Q h).prod ((Position.draw r).prod (μ.prod ((kg.prod kg).prod dk))))
        (fun b w ↦ (F w.1 w.2.1 w.2.2.1 (OneKey.Meter.challenge b w.2.2.2)).value) ≤
          keyGap kg dk c := by
  obtain ⟨a,i,t,ha,hi,ht,s⟩ := fix_three (draw Q h) (Position.draw r) μ
    ((kg.prod kg).prod dk)
    (fun b w ↦ (F w.1 w.2.1 w.2.2.1 (OneKey.Meter.challenge b w.2.2.2)).value)
  exact ⟨_,⟨a,i,t,ha,hi,ht,rfl⟩,s⟩

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] [Countable P.PK] [Countable P.SK]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK] in
theorem fix_cipher (dk : Measure P.DK) [IsProbabilityMeasure dk]
    (coins : Measure P.Coins) [IsProbabilityMeasure coins]
    (F : Address → Nat → X → Cipher P) :
    ∃ c, Sampled Q h r μ F c ∧
      gap ((draw Q h).prod ((Position.draw r).prod (μ.prod (dk.prod coins))))
        (fun b w ↦ (serve (F w.1 w.2.1 w.2.2.1)
          (Single.Meter.challenge b w.2.2.2.1 w.2.2.2.2)).value) ≤ cipherGap dk coins c := by
  obtain ⟨a,i,t,ha,hi,ht,s⟩ := fix_three (draw Q h) (Position.draw r) μ (dk.prod coins)
    (fun b w ↦ (serve (F w.1 w.2.1 w.2.2.1)
      (Single.Meter.challenge b w.2.2.2.1 w.2.2.2.2)).value)
  exact ⟨_,⟨a,i,t,ha,hi,ht,rfl⟩,s⟩

theorem steps {v u b : Nat} (le : v * (u+1) ≤ b) : v ≤ b :=
  (Nat.le_mul_of_pos_right v (Nat.succ_pos u)).trans le

end Proofs.BeeKEM.Security.Oracle.Atomic
