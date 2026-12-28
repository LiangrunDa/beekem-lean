module

public import Proofs.BeeKEM.Security.SelectLevelsDensityAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Oracle Oracle.Paper
open Oracle.RandomBits (Program)

variable {P : Suite} {n r : Nat}

def log : List (Register 3 2) :=
  [.enroll 0,.enroll 1,.enroll 2,.test 0 0 1,.test 1 0 2]

theorem legal (reveal : Bool) : registered reveal log := by
  simp [registered,log,chronological,validRequest,permitted,untouched]

def compareKeys (bit : P.DK → Bool) (fee : Nat) : HK P 3 2 :=
  .ask 0 (.enroll 0) fun _ ↦
  .ask 0 (.enroll 1) fun x ↦
  .ask 0 (.enroll 2) fun y ↦
  .ask 0 (.test 0 0 1) fun a ↦
  .ask 0 (.test 1 0 2) fun b ↦
  .stop ⟨@decide (x = y) (P.eqPK x y) && (bit a != bit b),fee+fee+4⟩

def test (bit : P.DK → Bool) (fee : Nat) : Program (HK P 3 2) :=
  ⟨0,fun _ ↦ ⟨some (compareKeys bit fee),1⟩⟩

variable (bit : P.DK → Bool) (fee : Nat)

theorem within (reveal : Bool) :
    (test bit fee).Within (price (registered reveal)) (fee+fee+10) := by
  refine ⟨Nat.zero_le _,fun t ↦ ⟨fee+fee+9,?_,?_⟩⟩
  · change 1 + _ ≤ _
    omega
  intro c eq o
  obtain rfl : compareKeys bit fee = c := Option.some.inj eq
  refine ⟨legal reveal,?_⟩
  simp only [compareKeys,Tree.run]
  omega

theorem real (x : Bits (test bit fee).width × KeyTape P 3 2) :
    result (test bit fee) hkAnswer true x = false := by
  change (decide ((x.2.1 1).1 = (x.2.1 2).1) &&
    (bit (P.share (x.2.1 1).1 (x.2.1 0).2) != bit (P.share (x.2.1 2).1 (x.2.1 0).2))) = false
  by_cases eq : (x.2.1 1).1 = (x.2.1 2).1 <;> simp [eq]

theorem ideal (x : Bits (test bit fee).width × KeyTape P 3 2) :
    result (test bit fee) hkAnswer false x = true ↔
      (x.2.1 1).1 = (x.2.1 2).1 ∧ bit (x.2.2 0) ≠ bit (x.2.2 1) := by
  change (decide ((x.2.1 1).1 = (x.2.1 2).1) &&
    (bit (x.2.2 0) != bit (x.2.2 1))) = true ↔ _
  simp

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration
