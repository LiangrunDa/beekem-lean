module

public import Proofs.BeeKEMVariants.D1.Retry.Branch

/-!
Expansion to terminal tests. Only the two signs on each side branch again.
The additive loss does not multiply by the number of slots at each level.
-/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators

variable {B : ℕ} {α : Type}
variable (T : Tree B α)

def Stops : ℕ → Select B α → Prop
  | 0, sel => ∀ x, sel (plain x) = none
  | h+1, sel => ∀ r, Stops h (down T sel r)

/-- Number of signed tasks, excluding the empty layer. -/
def tasks : ℕ → ℕ
  | 0 => 0
  | h+1 => 1 + 4 * tasks h

theorem tasks_eq (h : ℕ) : tasks h = ∑ d ∈ range h, 4^d := by
  induction h with
  | zero => simp [tasks]
  | succ h ih =>
    rw [tasks, ih, sum_range_succ', mul_sum, pow_zero, add_comm 1]
    simp only [pow_succ']

variable [Fintype α] [Nonempty α]
variable (sel : Select B α) (F : Score B α) (R : ℕ) (s : Rule)

theorem sample_paid :
    paid sel F R s = amount sel (run sel F R s) :=
  by_prefix _ _ (fun j d y ↦ run_prefix j d s y sel F R 0)

theorem stopped (hs : Stops T 0 sel) : gap sel F R = 0 := by
  rw [Stops] at hs
  rw [gap, sample_paid]
  simp [amount,hs]

def term (r : Bool) := direct T sel F R r + nested T sel F R r

def tests : ℕ → Select B α → Score B α → ℝ
  | 0, _, _ => 0
  | h+1, u, f =>
      let go := fun r ↦ term T u f R r +
        (tests h (down T u r) (back u f R (low r)) -
         tests h (down T u r) (back u f R (high r)))
      go false + go true

private theorem triangle {x y z a b : ℝ} (hx : |x| ≤ a)
    (hy : |y| ≤ b) (hz : |z| ≤ b) : |x + (y + z)| ≤ a + (b + b) :=
  (abs_add_le ..).trans (add_le_add hx ((abs_add_le ..).trans (add_le_add hy hz)))

theorem expand (h : ℕ) (hs : Stops T h sel) (hf : Bounded F) :
    |gap sel F R - tests T R h sel F| ≤
      ((B:ℝ) / ((R:ℝ)+1)) * (tasks h : ℝ) := by
  induction h generalizing sel F with
  | zero => simp [stopped T sel F R hs, tests, tasks]
  | succ h ih =>
    rw [Stops] at hs
    let e := (B:ℝ) / ((R:ℝ)+1)
    let err := fun r t ↦
      gap (down T sel r) (back sel F R t) R -
      tests T R h (down T sel r) (back sel F R t)
    have side (r : Bool) :
        |err r (low r) - err r (high r)| ≤ e * tasks h + e * tasks h :=
      (abs_sub ..).trans (add_le_add
        (ih _ _ (hs r) (back_bounds sel F R _ hf))
        (ih _ _ (hs r) (back_bounds sel F R _ hf)))
    have split :
        gap sel F R - tests T R (h+1) sel F =
        (amount sel F - paid sel F R 0) +
        ((err false (low false) - err false (high false)) +
         (err true (low true) - err true (high true))) := by
      have a := branch T sel F R false
      have b := branch T sel F R true
      rw [tests]
      simp only [err, term, gap, low, high, Bool.false_eq_true, ↓reduceIte] at a b ⊢
      linear_combination a + b
    rw [split, tasks]
    refine (triangle (entry sel F R hf) (side false) (side true)).trans ?_
    dsimp only [e]
    push_cast
    exact le_of_eq (by ring)

end BeeKEMVariants.Dynamic.Replay
end
