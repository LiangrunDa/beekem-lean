module

public import Proofs.BeeKEM.Security.PhaseLearningRule
public import Proofs.BeeKEM.Security.CommonPackCostKeyedDirectory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

variable {P : Suite} {m q h w t p : Nat}

def power (w : Nat) : Nat → Tick Nat
  | 0 => ⟨1,1⟩
  | i+1 =>
    let y := power w i
    ⟨y.value*w,y.steps+3⟩

theorem power_value (w i : Nat) : (power w i).value = w^i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [power,ih,pow_succ]

theorem power_steps (w i : Nat) : (power w i).steps = 3*i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [power,ih]; omega

variable (pw : 0 < w) (s : Fin (w^t)) (j : Fin t)

def digit : Tick (Fin w) :=
  let a := power w j.val
  ⟨⟨s.val / a.value % w,Nat.mod_lt _ pw⟩,a.steps+5⟩

theorem digit_value : (digit pw s j).value = select pw t s.val j := by
  apply Fin.ext
  simp only [digit,power_value,select,Nat.mod_eq_of_lt s.isLt]
  rfl

theorem digit_steps : (digit pw s j).steps ≤ 3*t+6 := by
  simp only [digit,power_steps]
  omega

theorem power_cap (i : Nat) (hi : i ≤ t) (pw : 0 < w) :
    (power w i).value ≤ w^t := by
  rw [power_value]
  exact Nat.pow_le_pow_right pw hi

theorem registers :
    s.val < w^t ∧ (power w j.val).value ≤ w^t ∧
    s.val / (power w j.val).value < w^t ∧ (digit pw s j).value.val < w^t :=
  ⟨s.isLt,power_cap _ j.isLt.le pw,(Nat.div_le_self _ _).trans_lt s.isLt,
    (digit pw s j).value.isLt.trans_le
      (by simpa using Nat.pow_le_pow_right pw (show 1 ≤ t from Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt))⟩

structure Code (D : Rule P m q h) where
  initial : (u : User m) → ({a : User m // a < u} → P.PK) → Tick Bool
  read : (j : Wide.Slot q) → (User m → P.PK) →
    ({i : Wide.Slot q // i < j} → Fin h → P.PK) → List (Query (User m)) → Tick Bool
  initial_value : ∀ u a, (initial u a).value = D.initial u a
  read_value : ∀ i keys prev xs, (read i keys prev xs).value = D.read i keys prev xs

structure Code.Within {D : Rule P m q h} (V : Code D) (p : Nat) : Prop where
  initial : ∀ u a, (V.initial u a).steps ≤ p
  read : ∀ i keys prev xs, xs.length ≤ q+1 → ViewBound xs (q+1) →
    (V.read i keys prev xs).steps ≤ p

abbrev Source (R : Pool P m q h w) := ∀ i, Tick (Code (R i))

variable {R : Pool P m q h w} (V : Source R) (pt : 0 < t)

def Within (p : Nat) : Prop := ∀ i, (V i).steps ≤ p ∧ (V i).value.Within p

def routine : Routine (bundle R pw pt s.val) where
  slice := Slicer.through
  use := Compile.unrestricted m
  initial j u keys :=
    let i := digit pw s j
    let rule := V i.value
    let y := rule.value.initial u keys
    ⟨y.value,i.steps+rule.steps+y.steps+5⟩
  read j a keys prev xs :=
    let i := digit pw s j
    let rule := V i.value
    let y := rule.value.read a keys prev xs
    ⟨y.value,i.steps+rule.steps+y.steps+5⟩
  initial_value j u keys := by simp only [Code.initial_value,digit_value,bundle]
  read_value j a keys prev xs := by simp only [Code.read_value,digit_value,bundle]

def price (q t p : Nat) := Slicer.price q + 1 + (3*t+6+p+p+5)

theorem routine_within (ok : Within V p) :
    (routine pw s V pt).Within (price q t p) where
  slice j xs len views :=
    (Slicer.through_within j xs len views).trans (by unfold price; omega)
  use _ _ := by change 1 ≤ price q t p; unfold price; omega
  initial j u keys := by
    obtain ⟨a,b⟩ := ok (digit pw s j).value
    exact (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (digit_steps pw s j) a) (b.initial u keys)) 5).trans (Nat.le_add_left _ _)
  read j i keys prev xs len views := by
    obtain ⟨a,b⟩ := ok (digit pw s j).value
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (digit_steps pw s j) a)
      (b.read i keys prev xs len views)) 5).trans (Nat.le_add_left _ _)

theorem price_poly {q t p : Nat → Nat} (pq : PolyBound q) (pt : PolyBound t) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (q z) (t z) (p z)) :=
  let one := (((PolyBound.const 3).mul pt).add (PolyBound.const 6))
  ((Slicer.price_poly pq).add (PolyBound.const 1)).add
    (((one.add pp).add pp).add (PolyBound.const 5))

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
