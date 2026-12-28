module

public import Proofs.BeeKEMVariants.Selection.SingleRetry

/-!
A checkpoint is the immutable part of a complete random tape with explicit
per-slot interventions. Replaying from a later checkpoint preserves every
earlier intervention. Ordinary tapes have no interventions.
-/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators

variable {B : ℕ} {α : Type}

abbrev Rule := Fin 3
abbrev Coins (B : ℕ) (α : Type) := Fin B → α
abbrev Env (B : ℕ) (α : Type) := Fin B → α × Rule
abbrev Select (B : ℕ) (α : Type) := Env B α → Option (Fin B)
abbrev Score (B : ℕ) (α : Type) := Fin B → Env B α → ℝ

def plain (x : Coins B α) : Env B α := fun i ↦ (x i,0)

def start (d : Env B α) (b : Fin B) (s : Rule) (y : Coins B α) : Env B α :=
  fun i ↦ if i < b then d i else (y i, if i = b then s else 0)

def splice (b : Fin B) (x y : Coins B α) : Coins B α := fun i ↦ if i < b then x i else y i

def exchange (b : Fin B) : Equiv.Perm (Coins B α × Coins B α) :=
  Function.Involutive.toPerm (fun z ↦ (splice b z.1 z.2,splice b z.2 z.1)) (by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> simp [splice] <;> split <;> rfl)

variable (b : Fin B) (d : Env B α) (s : Rule) (x y : Coins B α)

theorem plain_start : start (plain x) b 0 y = plain (splice b x y) := by
  funext i
  by_cases h : i < b <;> simp [start, plain, splice, h]

theorem keep {a : Fin B} (h : a < b) : start d b s y a = d a := by simp [start,h]

@[simp] theorem newest : start d b s y b = (y b, s) := by simp [start]

@[simp] theorem reset {a : Fin B} (h : b < a) : start d b s y a = (y a, 0) := by
  simp [start, h.not_gt, h.ne']

theorem erase {a : Fin B} (h : b ≤ a) (r : Rule) :
    start (start d a r x) b s y = start d b s y := by
  funext i
  by_cases hi : i < b
  · rw [keep b _ s y hi, keep a d r x (hi.trans_le h), keep b d s y hi]
  simp [start,hi]

def trial (sel : Select B α) (b : Fin B) (s : Rule) (d : Env B α)
    (y : Coins B α) : Option (Env B α) :=
  let e := start d b s y
  if sel e = some b then some e else none

variable [Fintype α] [Nonempty α]
variable (sel : Select B α) (F : Score B α) (R : ℕ)

def chance (sel : Select B α) (b : Fin B) (d : Env B α) :=
  mass (trial sel b 0 d)

def run (sel : Select B α) (F : Score B α) (R : ℕ) (s : Rule) : Score B α :=
  fun b d ↦ first (trial sel b s d) (F b) R

def amount (sel : Select B α) (F : Score B α) : ℝ :=
  𝔼 x : Coins B α, (sel (plain x)).elim 0 (fun j ↦ F j (plain x))

def paid (sel : Select B α) (F : Score B α) (R : ℕ) (s : Rule) : ℝ :=
  ∑ j, 𝔼 x : Coins B α, chance sel j (plain x) * run sel F R s j (plain x)

def gap (sel : Select B α) (F : Score B α) (R : ℕ) :=
  amount sel F - paid sel F R 2

omit [Nonempty α] in
theorem run_prefix (r : Rule) :
    run sel F R s b (start d b r y) = run sel F R s b d := by
  have eq : trial sel b s (start d b r y) = trial sel b s d := by
    funext z
    rw [trial, trial, erase b d s y z (le_refl b) r]
  rw [run, run, eq]

def Bounded (F : Score B α) : Prop := ∀ b d, 0 ≤ F b d ∧ F b d ≤ 1

theorem run_bound (hF : Bounded F) : Bounded (run sel F R s) :=
  fun j _ ↦ first_bounds _ _ (hF j) _

theorem resample (f : Coins B α → ℝ) :
    (𝔼 x, 𝔼 y, f (splice b x y)) = 𝔼 x, f x := by
  calc
    _ = 𝔼 x, 𝔼 _y : Coins B α, f x := by
      rw [← expect_product', ← expect_product', univ_product_univ]
      exact Fintype.expect_equiv (exchange b) _ _ fun _ ↦ rfl
    _ = _ := by simp only [Fintype.expect_const]

theorem by_slot :
    (∑ j, 𝔼 x : Coins B α, step (trial sel j 0 (plain x)) (F j) 0) = amount sel F := by
  have e (j : Fin B) :
      (𝔼 x : Coins B α, step (trial sel j 0 (plain x)) (F j) 0) =
      𝔼 x : Coins B α, if sel (plain x) = some j then F j (plain x) else 0 := by
    rw [← resample j (fun x ↦ if sel (plain x) = some j then F j (plain x) else 0)]
    refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ ?_
    simp only [trial, plain_start]
    split <;> rfl
  simp_rw [e]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ ↦ ?_
  cases sel (plain x) <;> simp

theorem by_prefix (h : ∀ j d y, F j (start d j 0 y) = F j d) :
    (∑ j, 𝔼 x : Coins B α, chance sel j (plain x) * F j (plain x)) = amount sel F := by
  rw [← by_slot]
  refine sum_congr rfl fun j _ ↦ expect_congr rfl fun x _ ↦ ?_
  rw [chance, mass, step, expect_mul, step]
  refine expect_congr rfl fun y _ ↦ ?_
  unfold trial
  dsimp only
  split <;> simp [h]

theorem entry (h : Bounded F) :
    |amount sel F - paid sel F R 0| ≤ (B:ℝ) / ((R:ℝ)+1) := by
  rw [← by_slot, paid, ← sum_sub_distrib]
  simp_rw [← expect_sub_distrib]
  rw [abs_of_nonneg (by
    exact sum_nonneg fun j _ ↦ expect_nonneg fun x _ ↦
      (entry_error (trial sel j 0 (plain x)) _ (h j) R).1)]
  refine le_trans (b := ∑ _j : Fin B, (1:ℝ) / ((R:ℝ)+1))
    (sum_le_sum fun j _ ↦ expect_le univ_nonempty fun x _ ↦
      (entry_error (trial sel j 0 (plain x)) _ (h j) R).2) ?_
  simp [div_eq_mul_inv]

end BeeKEMVariants.Dynamic.Replay
end
