module

public import Proofs.BeeKEMVariants.D1.Retry.Inside

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay.TaskBound
open Finset
open scoped BigOperators

variable {B : ℕ} {α β Ω : Type} [Fintype α] [Fintype Ω]

def follow (g : α → β) (T : Tree B β) (R : ℕ) :
    List (Bool × Bool) → Select B β → Score B β → Select B β × Score B β
  | [], u, f => (u,f)
  | (r,s) :: p, u, f =>
    follow g T R p (down T u r) (returnTo g u f R (if s then high r else low r))

variable (g : α → β) (T : Ω → Tree B β)
    (sel : Ω → Select B β) (F : Ω → Score B β) (R : ℕ) (η : ℝ)

structure Slots : Prop where
  quiet : ∀ ω r, Quiet g (T ω) (sel ω) (F ω) R r
  leaf : ∀ r b q i, i < R →
    |𝔼 ω, 𝔼 w : Coins B α,
      directSlot g (T ω) (sel ω) (F ω) R r b q (plain (g ∘ w)) i| ≤ η
  inner : ∀ r a j i, j < R → i < R →
    |𝔼 ω, 𝔼 w : Coins B α,
      insideSlot g (T ω) (sel ω) (F ω) R r a (plain (g ∘ w)) j i| ≤ η

def Covers (h : ℕ) : Prop :=
  ∀ p : List (Bool × Bool), p.length < h →
    Slots g T (fun ω ↦ (follow g (T ω) R p (sel ω) (F ω)).1)
      (fun ω ↦ (follow g (T ω) R p (sel ω) (F ω)).2) R η

def loss (B R h : ℕ) := tasks h * 2 * (B^2 * R + B * R^2)

variable {g T sel F R η} {h : ℕ}

theorem Covers.root (c : Covers g T sel F R η (h+1)) : Slots g T sel F R η :=
  c [] (Nat.succ_pos _)

theorem Covers.child (c : Covers g T sel F R η (h+1)) (r s : Bool) :
    Covers g T (fun ω ↦ down (T ω) (sel ω) r)
      (fun ω ↦ returnTo g (sel ω) (F ω) R (if s then high r else low r)) R η h :=
  fun p hp ↦ c ((r,s) :: p) (Nat.succ_lt_succ hp)

private theorem triple {ι κ μ : Type} {a : Finset ι} {b : Finset κ} {c : Finset μ}
    {f : Ω → ι → κ → μ → ℝ}
    (each : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ c, |𝔼 ω, f ω i j k| ≤ η) :
    |𝔼 ω, ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, f ω i j k| ≤ (a.card : ℝ) * b.card * c.card * η := by
  simp only [expect_sum_comm]
  calc
    _ ≤ ∑ _i ∈ a, ∑ _j ∈ b, ∑ _k ∈ c, η := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi ↦ ?_)
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj ↦ ?_)
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (each i hi j hj))
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

variable [Nonempty α]

theorem Slots.term_le (ok : Slots g T sel F R η) (r : Bool) :
    |𝔼 ω, term (pull g (T ω)) (read g (sel ω)) (pay g (F ω)) R r| ≤
      ((B : ℝ)^2 * R + B * (R : ℝ)^2) * η := by
  have dl (ω : Ω) := direct_sum g (T ω) (sel ω) (F ω) R r (ok.quiet ω r)
  simp only [term, dl, inside_sum, expect_add_distrib]
  refine (abs_add_le ..).trans ((add_le_add (triple (η := η) ?_) (triple (η := η) ?_)).trans ?_)
  · intro b _ q _ i hi
    exact ok.leaf r b q i (mem_range.mp hi)
  · intro a _ j hj i hi
    exact ok.inner r a j i (mem_range.mp hj) (mem_range.mp hi)
  · simp only [card_univ, Fintype.card_fin, card_range]
    exact le_of_eq (by ring)

theorem Covers.tests_le (c : Covers g T sel F R η h) :
    |𝔼 ω, tests (pull g (T ω)) R h (read g (sel ω)) (pay g (F ω))| ≤
      (loss B R h : ℝ) * η := by
  induction h generalizing sel F with
  | zero => simp [tests,loss,tasks]
  | succ h ih =>
    let next (r : Bool) (s : Rule) (ω : Ω) :=
      tests (pull g (T ω)) R h (read g (down (T ω) (sel ω) r))
        (pay g (returnTo g (sel ω) (F ω) R s))
    have side (r : Bool) :
        |(𝔼 ω, term (pull g (T ω)) (read g (sel ω)) (pay g (F ω)) R r) +
          ((𝔼 ω, next r (low r) ω) - (𝔼 ω, next r (high r) ω))| ≤
        ((B : ℝ)^2 * R + B * (R : ℝ)^2) * η +
          ((loss B R h : ℝ) * η + (loss B R h : ℝ) * η) :=
      (abs_add_le ..).trans (add_le_add (c.root.term_le r)
        ((abs_sub ..).trans (add_le_add (ih (c.child r false)) (ih (c.child r true)))))
    simp only [tests,pull_down,lift_back,expect_add_distrib,expect_sub_distrib]
    refine (abs_add_le ..).trans ((add_le_add (side false) (side true)).trans ?_)
    rw [loss,loss,tasks]
    push_cast
    exact le_of_eq (by ring)

theorem Covers.heap_le {M : ℕ} (c : Covers g T sel F R η (Nat.clog 2 M + 1))
    (cert : ∀ ω (x : Coins B α) j, sel ω (plain (g ∘ x)) = some j →
      Session (T ω) M (plain (g ∘ x)) j)
    (bounded : ∀ ω, Bounded (pay g (F ω))) :
    |𝔼 ω, gap (read g (sel ω)) (pay g (F ω)) R| ≤
      ((B : ℝ) / ((R : ℝ) + 1)) * tasks (Nat.clog 2 M + 1) +
        (loss B R (Nat.clog 2 M + 1) : ℝ) * η := by
  let value (ω : Ω) := gap (read g (sel ω)) (pay g (F ω)) R
  let est (ω : Ω) := tests (pull g (T ω)) R (Nat.clog 2 M + 1)
    (read g (sel ω)) (pay g (F ω))
  have close : |𝔼 ω, (value ω - est ω)| ≤
      ((B : ℝ) / ((R : ℝ) + 1)) * tasks (Nat.clog 2 M + 1) := by
    refine (abs_expect_le ..).trans ?_
    by_cases hn : (univ : Finset Ω).Nonempty
    · refine expect_le hn fun ω _ ↦ ?_
      refine heap_expand (pull g (T ω)) _ _ R ?_ (bounded ω)
      intro x j hx
      apply pull_session g (T ω)
      rw [encode_plain]
      apply cert ω x j
      simpa only [read,Function.comp_apply,encode_plain] using hx
    rw [not_nonempty_iff_eq_empty.mp hn,expect_empty]
    positivity
  rw [expect_sub_distrib] at close
  calc
    _ = |((𝔼 ω, value ω) - (𝔼 ω, est ω)) + (𝔼 ω, est ω)| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add close c.tests_le)

end BeeKEMVariants.Dynamic.Replay.TaskBound
end
