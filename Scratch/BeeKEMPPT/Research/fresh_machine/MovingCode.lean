module

public import Scratch.BeeKEMPPT.Research.fresh_machine.MonotoneReplay
public import Scratch.BeeKEMPPT.Research.fresh_machine.ForestRead

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

def motion (x : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, |x (j+1) - x j|

theorem motion_step (x : ℕ → ℝ) (i : ℕ) :
    motion x (i+1) = motion x i + |x (i+1)-x i| := sum_range_succ _ _

theorem motion_mono (x : ℕ → ℝ) : Monotone (motion x) :=
  monotone_nat_of_le_succ fun i ↦ by rw [motion_step]; exact le_add_of_nonneg_right (abs_nonneg _)

def risingPart (x : ℕ → ℝ) (b : Bool) (i : ℕ) :=
  if b then motion x i + x i else motion x i

theorem part_mono (x : ℕ → ℝ) (b : Bool) : Monotone (risingPart x b) := by
  cases b
  · exact motion_mono x
  · apply monotone_nat_of_le_succ
    intro i
    simp only [risingPart,ite_true,motion_step]
    linarith [neg_le_abs (x (i+1)-x i)]

def Slow (n V : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i < n, x i ∈ Set.Icc (0:ℝ) 1) ∧ motion x n ≤ V

theorem part_range {x : ℕ → ℝ} {n V i : ℕ} (h : Slow n V x)
    (hi : i < n) (b : Bool) :
    risingPart x b i ∈ Set.Icc (0:ℝ) (V+1) := by
  have a : 0 ≤ motion x i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have v := (motion_mono x hi.le).trans h.2
  unfold risingPart
  split
  · exact ⟨add_nonneg a (h.1 i hi).1,add_le_add v (h.1 i hi).2⟩
  · exact ⟨a,v.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem crossing_exists (n : ℕ) (f : ℕ → ℝ) (r : ℝ) :
    ∃ i, r ≤ f i ∨ n ≤ i := ⟨n,Or.inr le_rfl⟩

def crossing (n : ℕ) (f : ℕ → ℝ) (r : ℝ) : Fin (n+1) :=
  ⟨Nat.find (crossing_exists n f r),
    Nat.lt_succ_of_le (Nat.find_min' (crossing_exists n f r) (Or.inr le_rfl))⟩

theorem crossing_iff {n i : ℕ} (hi : i < n) {f : ℕ → ℝ} (hf : Monotone f) (r : ℝ) :
    (crossing n f r).val ≤ i ↔ r ≤ f i := by
  change Nat.find (crossing_exists n f r) ≤ i ↔ _
  constructor
  · intro a
    exact ((Nat.find_spec (crossing_exists n f r)).resolve_right (by omega)).trans (hf a)
  · exact fun h ↦ Nat.find_min' _ (Or.inl h)

abbrev Levels (V q : ℕ) := Fin ((V+1)*q+1)

theorem grid_le {n V q i : ℕ} (hq : 0 < q) (hi : i < n)
    {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (low : 0 ≤ f i) (high : f i ≤ V+1)
    (eq : ∀ j : Levels V q, crossing n f (j.val/q) = crossing n g (j.val/q)) :
    f i - g i ≤ 1/(q:ℝ) := by
  have pos : 0 < (q:ℝ) := by positivity
  let k := ⌊f i * q⌋₊
  have b : k ≤ (V+1)*q := Nat.floor_le_of_le (by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right high pos.le)
  have l : (k:ℝ)/q ≤ f i := (div_le_iff₀ pos).mpr (Nat.floor_le (by positivity))
  have t := (crossing_iff hi hf _).mpr l
  have e := eq ⟨k,Nat.lt_succ_of_le b⟩
  change crossing n f ((k:ℝ)/q) = crossing n g ((k:ℝ)/q) at e
  rw [e] at t
  have u := (div_le_iff₀ pos).mp ((crossing_iff hi hg _).mp t)
  have v : f i*q < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ pos]
  linarith

abbrev MotionCode (D : Type) (n V q : ℕ) := TimeMarks (D × Bool × Levels V q) n

variable {D : Type}

def motionCode (n V q : ℕ) (x : D → ℕ → ℝ) : MotionCode D n V q :=
  fun a ↦ crossing n (risingPart (x a.1) a.2.1) ((a.2.2.val:ℝ)/q)

theorem code_close {n V q i : ℕ} (hq : 0 < q) (hi : i < n)
    {x y : D → ℕ → ℝ} (hx : ∀ d, Slow n V (x d)) (hy : ∀ d, Slow n V (y d))
    (eq : motionCode n V q x = motionCode n V q y) (d : D) :
    |x d i-y d i| ≤ 2/(q:ℝ) := by
  have both (b : Bool) :
      |risingPart (x d) b i-risingPart (y d) b i| ≤ 1/(q:ℝ) := by
    refine abs_sub_le_iff.mpr ⟨?_,?_⟩
    · exact grid_le (V := V) hq hi (part_mono _ _) (part_mono _ _)
        (part_range (hx d) hi b).1 (part_range (hx d) hi b).2
        (fun j ↦ congrFun eq (d,b,j))
    · exact grid_le (V := V) hq hi (part_mono _ _) (part_mono _ _)
        (part_range (hy d) hi b).1 (part_range (hy d) hi b).2
        (fun j ↦ congrFun eq.symm (d,b,j))
  have a := abs_le.mp (both true)
  have b := abs_le.mp (both false)
  simp only [risingPart,ite_true,Bool.false_eq_true,ite_false] at a b
  rw [abs_le]
  simp only [div_eq_mul_inv] at a b ⊢
  constructor <;> linarith

theorem code_price [Fintype D] [DecidableEq D] (n V q : ℕ) :
    log (Fintype.card (MotionCode D n V q)) =
      (Fintype.card D:ℝ)*(2*((V+1)*q+1))*log ((n:ℝ)+1) := by
  rw [stamp_price]
  simp only [Levels,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

end
end BeeKEM.GateFlow
