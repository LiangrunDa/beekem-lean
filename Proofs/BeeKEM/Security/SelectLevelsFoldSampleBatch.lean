module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleUpper

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Scheme

open scoped Classical

variable {d w N : Nat} (E : Scheme d w)

def address (d w B : Nat) := (d+w+B+1)*3+4

def width (d w B : Nat) := w + address d w B * d

def batch (d w B : Nat) := d + B * (width d w B + 1)

theorem room (d w B : Nat) : batch d w B + 1 ≤ 2^address d w B := by
  let s := d+w+B+1
  have sd : d ≤ s := by unfold s; omega
  have sw : w ≤ s := by unfold s; omega
  have sb : B ≤ s := by unfold s; omega
  have one : 1 ≤ s := Nat.succ_pos _
  have two : s ≤ s^2 := by simpa [pow_two] using Nat.mul_le_mul_left s one
  have three : s^2 ≤ s^3 := by
    rw [show s^3 = s^2*s from pow_succ s 2]
    simpa only [mul_one] using Nat.mul_le_mul_left (s^2) one
  calc
    _ ≤ s + s * (s + (s*3+4)*s + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add sd (Nat.mul_le_mul sb (Nat.add_le_add_right
        (Nat.add_le_add sw (Nat.mul_le_mul_left _ sd)) _))) _
    _ ≤ 16*s^3 := by linarith
    _ ≤ 16*(2^s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^address d w B := by
      change 16*(2^s)^3 = 2^(s*3+4)
      rw [pow_add 2 (s*3) 4,pow_mul 2 s 3,Nat.mul_comm]
      rfl

theorem batch_poly {d w B : Nat → Nat} (pd : PolyBound d) (pw : PolyBound w) (pb : PolyBound B) :
    PolyBound fun z ↦ batch (d z) (w z) (B z) :=
  let one := PolyBound.const 1
  let r := ((((pd.add pw).add pb).add one).mul (PolyBound.const 3)).add (PolyBound.const 4)
  pd.add (pb.mul ((pw.add (r.mul pd)).add one))

theorem choices (B : Nat) : Fintype.card (E.Code (batch d w B)) ≤ 2^width d w B := by
  refine (E.count _).trans ?_
  rw [width,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (room d w B) _)

theorem attainable (B : Nat) (yes : 1/2 < E.chance (batch d w B)) :
    ∃ a, B * E.risk a < 1 := by
  by_contra! no
  apply yes.not_ge
  exact E.upper (E.choices B) (by rw [batch,Nat.add_sub_cancel_left]) no

end Scheme

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning
