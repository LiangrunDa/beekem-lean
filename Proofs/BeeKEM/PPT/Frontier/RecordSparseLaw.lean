module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationSetup
public import Proofs.BeeKEM.PPT.Frontier.BatchKey
public import Proofs.BeeKEM.Security.OracleRandomBitsAttach

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Sparse

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Oracle
open Phase.Learning.Meter (Generator)

variable {P : Suite} (bit : P.DK → Bool)

def evaluate (s : Batch.Pair P) (y : Batch.Public P 2) (d : Fin 2 → P.DK) : Bool :=
  Paper.result (Registration.test (P := P) bit 0) Paper.hkAnswer false
    (fun _ ↦ false, Fin.cons s (fun j ↦ (y.peer j,s.2)),d)

def batch : Batch.HKR P (Batch.Pair P) := ⟨2, fun s y _ d ↦ evaluate bit s y d⟩

def single (i : Nat) (t : Batch.Tape P (Batch.Pair P) 2) : Atomic.Key P :=
  fun y ↦ OneKey.Meter.assemble i t y false (fun pub d ↦ ⟨evaluate bit t.1 pub d, 0⟩)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (S : Sources P Unit)

local notation "sample" => Batch.law (P := P) S.pairs S.pairs S.keys S.coins 2
local notation "test" => Registration.test (P := P) bit 0
local notation "paper" => Paper.kgLaw (P := P) S.pairs S.keys 3 2

omit [Countable P.Coins] [MeasurableSingletonClass P.Coins] in
theorem rate (b : Bool) :
    ((uniform (test).width).prod paper).real {x | Paper.result test Paper.hkAnswer b x = true} =
      (sample).real {x | (batch bit).run b x = true} := by
  let E := {x : Paper.KeyTape P 3 2 | Paper.result test Paper.hkAnswer b (fun _ ↦ false, x) = true}
  have meas : NullMeasurableSet E paper := (Set.to_countable E).measurableSet.nullMeasurableSet
  have left : MeasurePreserving Prod.snd ((uniform (test).width).prod paper) paper :=
    measurePreserving_snd
  let independent := Measure.pi fun _ : Fin 2 ↦ S.keys
  let coins := Measure.pi fun _ : Fin 2 ↦ S.coins
  have drop : MeasurePreserving Prod.fst (independent.prod coins) independent :=
    measurePreserving_fst
  have people := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ S.pairs) 0).symm _
  let join := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Batch.Pair P) 0).symm
  have right : MeasurePreserving
      (fun x : Batch.Tape P (Batch.Pair P) 2 ↦ (join x.2.1,x.2.2.1)) sample paper :=
    (people.prod drop).comp measurePreserving_snd
  refine Eq.trans (left.measureReal_preimage meas) ?_
  rw [← right.measureReal_preimage meas]
  congr 1
  ext t
  cases b <;> rfl

local notation "side" => OneKey.samples (P := P) S.pairs S.pairs S.keys S.coins 2
local notation "rateOf" => OneKey.prob S.pairs S.pairs S.keys S.coins
  (OneKey.compile (batch bit) 2)

theorem observed (h : Nat) (b : Bool) :
    ((Averaging.draw 1 h).prod ((Position.draw 2).prod side)).real
      {w | (single bit w.2.1 w.2.2.1 (OneKey.Meter.challenge b w.2.2.2)).value = true} =
      rateOf b := by
  let E := {x : Nat × OneKey.Sample P (Batch.Pair P) 2 |
    (OneKey.compile (batch bit) 2).play x.1 b x.2 = true}
  have drop : MeasurePreserving Prod.snd
      ((Averaging.draw 1 h).prod ((Position.draw 2).prod side)) ((Position.draw 2).prod side) :=
    measurePreserving_snd
  refine Eq.trans ?_ (drop.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet)
  congr 1
  ext w
  change (single bit w.2.1 w.2.2.1 (OneKey.Meter.challenge b w.2.2.2)).value = true ↔
    (OneKey.compile (batch bit) (batch bit).count).play w.2.1 b w.2.2 = true
  erw [single, OneKey.Meter.assemble_value, OneKey.Meter.trial_eq]
  rfl

theorem bound {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2)
    {h : Nat} {G : Generator (Flex.Machine.Address × Nat × Batch.Tape P (Batch.Pair P) 2)}
    (law : G.Law ((Averaging.draw 1 h).prod ((Position.draw 2).prod sample))) :
    Paper.advantage test Paper.hkAnswer paper ≤
      2 * RandomBits.keyGap S.pairs S.keys
        (RandomBits.compile G (fun t ↦ single bit t.2.1 t.2.2)) := by
  have twice := Paper.twice test Paper.hkAnswer paper (Set.to_countable _).measurableSet
  have signed := OneKey.signed S.pairs S.pairs S.keys S.coins (batch bit) pair (q := 2) le_rfl
  erw [Paper.gap, Atomic.gap, rate, rate, signed, Nat.cast_ofNat, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at twice
  rw [mul_left_cancel₀ two_ne_zero twice, ← observed bit S h, ← observed bit S h]
  exact RandomBits.attached ((S.pairs.prod S.pairs).prod S.keys) law (fun _ ↦ single bit)
    (fun b c w ↦ (c (OneKey.Meter.challenge b w)).value)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Sparse
