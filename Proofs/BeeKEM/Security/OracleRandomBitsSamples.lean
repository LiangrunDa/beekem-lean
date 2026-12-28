module

public import Proofs.BeeKEM.Security.OracleRandomBitsCost
public import Proofs.BeeKEM.Security.OracleAtomicSamples

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.Meter (Fair Primitive)
open Batch.Path (Sources)

variable {P : Nat → Suite} {bits m q h N Q : Nat → Nat}

variable {X : Nat → Type} (T : Primitive P) (G : ∀ z, Generator (X z)) (Q h N : Nat → Nat)

def keySamples (z : Nat) :
    Generator (Flex.Machine.Address × Nat × Batch.Tape (P z) (X z) (N z)) :=
  let pair := T.pairs z
  let keys := (T.keys z).vector (N z)
  let coins := (T.coins z).vector (N z)
  let tape := (G z).both ((pair.both (pair.vector (N z))).both (keys.both coins))
  (address (Q z) (h z)).both ((position (N z)).both tape)

def cipherSamples (z : Nat) :
    Generator (Flex.Machine.Address × Nat × CipherSample (P z) (X z) (N z)) :=
  let pub := (T.pairs z).first
  let keys := (T.keys z).vector (N z)
  let coins := (T.coins z).vector (N z)
  let tape := ((G z).both (pub.both (pub.vector (N z)))).both (keys.both coins)
  (address (Q z) (h z)).both ((position (N z)).both tape)

variable {T G Q h N} (ready : T.Fast) (gen : Generator.Fast G) (short : Short Q)
    (ph : PolyBound h) (pn : PolyBound N)

include ready gen short ph pn in
theorem key_fast : Generator.Fast (keySamples T G Q h N) := by
  have pairs := ready.pairs.both (ready.pairs.vector pn)
  have tape := gen.both (pairs.both ((ready.keys.vector pn).both (ready.coins.vector pn)))
  exact (address_fast short ph).both ((position_fast pn).both tape)

include ready gen short ph pn in
theorem cipher_fast : Generator.Fast (cipherSamples T G Q h N) := by
  have pub := ready.pairs.first.both (ready.pairs.first.vector pn)
  have tape := (gen.both pub).both ((ready.keys.vector pn).both (ready.coins.vector pn))
  exact (address_fast short ph).both ((position_fast pn).both tape)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

variable [∀ z, MeasurableSpace (X z)] (Q h N : Nat → Nat)
    (law : T.Law S) {μ : ∀ z, Measure (X z)} [∀ z, IsProbabilityMeasure (μ z)]
    (origin : ∀ z, (G z).Law (μ z))

include law origin

theorem key_law (z : Nat) :
    (keySamples T G Q h N z).Law ((Averaging.draw (Q z) (h z)).prod ((Position.draw (N z)).prod
      (Batch.law (μ z) (S z).pairs (S z).keys (S z).coins (N z)))) := by
  have p := law.pairs z
  have people := Generator.law_both _ _ p (Generator.law_vector _ (N z) p)
  have extra := Generator.law_both _ _ (Generator.law_vector _ (N z) (law.keys z))
    (Generator.law_vector _ (N z) (law.coins z))
  have samples := Generator.law_both _ _ (origin z) (Generator.law_both _ _ people extra)
  exact Generator.law_both _ _ (address_law _ _)
    (Generator.law_both _ _ (position_law _) samples)

theorem cipher_law (z : Nat) :
    (cipherSamples T G Q h N z).Law ((Averaging.draw (Q z) (h z)).prod ((Position.draw (N z)).prod
      (cipherLaw (μ z) (S z).pairs (S z).keys (S z).coins (N z)))) := by
  have := Atomic.cipher_prob (N z) (μ z) (S z).pairs (S z).keys (S z).coins
  have p := Generator.law_first _ (law.pairs z)
  have people := Generator.law_both _ _ p (Generator.law_vector _ (N z) p)
  have extra := Generator.law_both _ _ (Generator.law_vector _ (N z) (law.keys z))
    (Generator.law_vector _ (N z) (law.coins z))
  have samples := Generator.law_both _ _ (Generator.law_both _ _ (origin z) people) extra
  exact Generator.law_both _ _ (address_law _ _)
    (Generator.law_both _ _ (position_law _) samples)

end Proofs.BeeKEM.Security.Oracle.RandomBits
