module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Oracle Oracle.Paper
open Oracle.RandomBits (Program)

variable {P : Suite} {n r : Nat}

def first : {n : Nat} → Bits n → Bool
  | 0,_ => false
  | _+1,x => x 0

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit) (enc : P.DK → Bits n) (fee : Nat)

noncomputable def active (n : Nat) (p : ℝ≥0∞) := if n = 0 then 0 else p

theorem active_ne_top : active n (Groups.coincidence S) ≠ ⊤ := by
  unfold active Groups.coincidence
  split
  · exact ENNReal.zero_ne_top
  exact measure_ne_top _ _

theorem zero_advantage :
    Paper.advantage (test (P := P) (fun _ ↦ false) fee) hkAnswer
      (kgLaw S.pairs S.keys 3 2) = 0 := by
  let p := test (P := P) (fun _ ↦ false) fee
  have no : {x | result p hkAnswer false x = true} = ∅ := by
    ext x
    simp [p,ideal]
  have yes : {x | result p hkAnswer true x = true} = ∅ := by
    ext x
    simp [p,real]
  have eq := Paper.twice p hkAnswer (kgLaw S.pairs S.keys 3 2) (by rw [no]; exact MeasurableSet.empty)
  rw [Paper.gap,Atomic.gap,no,yes,sub_self,abs_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left two_ne_zero

variable [Countable P.PK] [MeasurableSingletonClass P.PK]
    [Countable P.DK] [MeasurableSingletonClass P.DK]

theorem all_widths (law : MeasurePreserving enc S.keys (uniform n)) :
    4 * Paper.advantage (test (P := P) (first ∘ enc) fee) hkAnswer (kgLaw S.pairs S.keys 3 2) =
      (active n (Groups.coincidence S)).toReal := by
  cases n with
  | zero =>
    change 4 * Paper.advantage (test (P := P) (fun _ ↦ false) fee) _ _ = _
    rw [zero_advantage,mul_zero]
    simp [active]
  | succ n =>
    simp only [active,Nat.succ_ne_zero,ite_false]
    apply exact_advantage
    intro b
    refine Eq.trans ?_ (Live.Growing.RepeatedRecovery.Broadcast.Adaptive.bit_uniform (n := n) b)
    exact congrArg ENNReal.toReal (law.measure_preimage
      (Set.to_countable {y : Bits (n+1) | y 0 = b}).measurableSet.nullMeasurableSet)

theorem exact_mass (law : MeasurePreserving enc S.keys (uniform n)) :
    (4 : ℝ≥0∞) * ENNReal.ofReal (Paper.advantage (test (P := P) (first ∘ enc) fee)
      hkAnswer (kgLaw S.pairs S.keys 3 2)) = active n (Groups.coincidence S) := by
  have eq := congrArg ENNReal.ofReal (all_widths S enc fee law)
  rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_toReal (active_ne_top S),ENNReal.ofReal_ofNat] at eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration
