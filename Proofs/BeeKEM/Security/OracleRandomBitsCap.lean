module

public import Proofs.BeeKEM.Security.OracleRandomBitsOriginalTests
public import Proofs.BeeKEM.Security.OracleRandomBitsTaggedTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.Meter (Generator Primitive)
open Batch.Path (Sources)

theorem compile_gap_congr {X A Y : Type} [MeasurableSpace Y] {G : Generator X}
    {F L : X → A} {ν : Measure Y} {test : Bool → A → Y → Bool}
    (same : ∀ b x y, test b (F x) y = test b (L x) y) :
    (compile G F).gap ν test = (compile G L).gap ν test := by
  unfold Program.gap
  apply congrArg (Atomic.gap ((uniform (Nat.clog 2 G.width)).prod ν))
  funext b x
  unfold Program.run
  erw [value G F x.1,value G L x.1]
  by_cases h : (Lottery.AddressSampler.rank _ x.1).val < G.width
  · erw [dite_eq_left h,dite_eq_left h]
    exact same _ _ _
  · erw [dite_eq_right h,dite_eq_right h]

variable {P : Nat → Suite} {bits m q h Q : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {T : Primitive P} {u : Nat → Nat}

namespace Original

variable {D : Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q}
    (V : Compile.Original.Devices D) {z k l : Nat}
    {kg : Measure (Batch.Pair (P z))} {dk : Measure (P z).DK}
    {coins : Measure (P z).Coins} {e : (P z).SK ↪ Bits (bits z)}

omit [∀ z, MeasurableSpace (P z).Coins] in
theorem key_same (same : D z k = D z l) :
    keyGap kg dk (shared T V z k) = keyGap kg dk (shared T V z l) := by
  apply compile_gap_congr
  intro b x y
  refine (Raw.Machine.queryOne_value (V z k) x.1 x.2.1 b (x.2.2,y)).trans ?_
  refine Eq.trans ?_ (Raw.Machine.queryOne_value (V z l) x.1 x.2.1 b (x.2.2,y)).symm
  rw [same]

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK] in
theorem cipher_same (same : D z k = D z l) :
    cipherGap dk coins (encrypted T V z k) = cipherGap dk coins (encrypted T V z l) := by
  apply compile_gap_congr
  intro b x y
  refine (Raw.Machine.queryCipher_value (V z k) x.1 x.2.1 b (x.2.2,y)).trans ?_
  refine Eq.trans ?_ (Raw.Machine.queryCipher_value (V z l) x.1 x.2.1 b (x.2.2,y)).symm
  rw [same]

omit [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem output_same (same : D z k = D z l) :
    outputGap kg e (exposed T V z k) = outputGap kg e (exposed T V z l) := by
  apply compile_gap_congr
  intro b x y
  simp only [Raw.Machine.out_value,same]

end Original

namespace Tagged

variable {D : Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q}
    (V : Flex.Machine.Devices D) {z k l : Nat}
    {kg : Measure (Batch.Pair (P z))} {dk : Measure (P z).DK}
    {coins : Measure (P z).Coins}

omit [∀ z, MeasurableSpace (P z).Coins] in
theorem key_same (same : D z k = D z l) :
    keyGap kg dk (shared T V z k) = keyGap kg dk (shared T V z l) := by
  apply compile_gap_congr
  intro b x y
  refine (Flex.Machine.queryOne_value (V z k) x.1 x.2.1 b (x.2.2,y)).trans ?_
  refine Eq.trans ?_ (Flex.Machine.queryOne_value (V z l) x.1 x.2.1 b (x.2.2,y)).symm
  rw [same]

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK] in
theorem cipher_same (same : D z k = D z l) :
    cipherGap dk coins (encrypted T V z k) = cipherGap dk coins (encrypted T V z l) := by
  apply compile_gap_congr
  intro b x y
  refine (Flex.Machine.queryCipher_value (V z k) x.1 x.2.1 b (x.2.2,y)).trans ?_
  refine Eq.trans ?_ (Flex.Machine.queryCipher_value (V z l) x.1 x.2.1 b (x.2.2,y)).symm
  rw [same]

end Tagged

end Proofs.BeeKEM.Security.Oracle.RandomBits
