module

public import Proofs.BeeKEM.Security.OracleRandomBitsAddress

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

def bitsOf (n : Nat) : Generator (Bits n) := (Fair.identity n).generator

theorem bits_law (n : Nat) : (bitsOf n).Law (uniform n) :=
  Fair.law _ (Fair.identity_law _)

theorem bits_fast (pb : PolyBound bits) : Generator.Fast (fun z ↦ bitsOf (bits z)) :=
  Fair.fast (Fair.identity_fast pb)

variable (T : Primitive P) (bits m q h : Nat → Nat)

def number (n : Nat) : ↥(Finset.range n) ≃ Fin n :=
  ⟨fun i ↦ ⟨i.val,Finset.mem_range.mp i.property⟩,
    fun i ↦ ⟨i.val,Finset.mem_range.mpr i.isLt⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩

def reserve (z : Nat) : Generator (Plain.Tapes P bits m q h z) :=
  let g := bitsOf (bits z)
  ((((T.protocol m q h z).both (g.array (number (q z+1)))).both g).both
    ((g.vector (h z)).vector (q z+1)))

def pool (z : Nat) :
    Generator (Batch.Pool.Private (P z) (Plain.Tapes P bits m q h z) (bits z) (h z)
      (sizes m q h z)) :=
  (((T.origin z).both (bitsOf (bits z))).both (reserve T bits m q h z)).both
    (((T.pairs z).both (T.extra m q h z)).vector (h z))

def original (z : Nat) : Generator (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
  (pool T bits m q h z).both ((bitsOf (bits z)).vector (h z))

def tagged (z : Nat) : Generator (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
  (pool T bits m q h z).both ((T.keys z).vector (h z))

def publicTape (Q : Nat → Nat) (z : Nat) :
    Generator (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
  let raw := (pool T bits m q h z).both ((T.pairs z).first.vector (sizes m q h z))
  let side := (raw.both ((bitsOf (bits z)).vector (h z))).both (T.extra m q h z)
  (address (Q z) (h z)).both side

variable {T}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

variable (law : T.Law S)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)

include law root

theorem reserve_law (z : Nat) :
    (reserve T bits m q h z).Law (Plain.inputs m q h S bits z).side := by
  have head : (T.protocol m q h z).Law (draws (S z) (m z) (q z) (h z)) :=
    law.exact m q h root z
  have a := bits_law (bits z)
  exact Generator.law_both _ _ (Generator.law_both _ _
    (Generator.law_both _ _ head (Generator.law_array _ (number (q z+1)) a)) a)
    (Generator.law_vector _ (q z+1) (Generator.law_vector _ (h z) a))

omit root in
theorem extra_law (z : Nat) :
    (T.extra m q h z).Law (Batch.Pool.extras (P := P z)
      (S z).keys (S z).coins (sizes m q h z)) :=
  Generator.law_both _ _ (Generator.law_vector _ _ (law.keys z))
    (Generator.law_vector _ _ (law.coins z))

theorem pool_law (z : Nat) :
    (pool T bits m q h z).Law
      (Batch.Pool.own (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)) := by
  have head : (T.origin z).Law (S z).root := by
    rw [root]
    exact Generator.law_both _ _ (Generator.law_first _ (law.pairs z)) (law.pairs z)
  exact Generator.law_both _ _ (Generator.law_both _ _
    (Generator.law_both _ _ head (bits_law _)) (reserve_law bits m q h law root z))
    (Generator.law_vector _ _ (Generator.law_both _ _ (law.pairs z) (extra_law m q h law z)))

theorem original_law (z : Nat) :
    (original T bits m q h z).Law
      (Raw.own (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)) :=
  Generator.law_both _ _ (pool_law bits m q h law root z) (Generator.law_vector _ _ (bits_law _))

theorem tagged_law (z : Nat) :
    (tagged T bits m q h z).Law
      (Flex.own (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)) :=
  Generator.law_both _ _ (pool_law bits m q h law root z) (Generator.law_vector _ _ (law.keys z))

theorem public_law (Q : Nat → Nat) (z : Nat) :
    (publicTape T bits m q h Q z).Law
      (Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z) (Q z)) := by
  have people := Generator.law_vector _ (sizes m q h z) (Generator.law_first _ (law.pairs z))
  have sample := Generator.law_both _ _ (pool_law bits m q h law root z) people
  have rows := Generator.law_both _ _ sample (Generator.law_vector _ (h z) (bits_law (bits z)))
  exact Generator.law_both _ _ (address_law _ _)
    (Generator.law_both _ _ rows (extra_law m q h law z))

end Proofs.BeeKEM.Security.Oracle.RandomBits
