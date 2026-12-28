module

public import Proofs.BeeKEMVariants.D1.Retry.Direct

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators

variable {B : ℕ} {α β : Type} [Fintype α] [Nonempty α]
variable (g : α → β) (T : Tree B β) (sel : Select B β) (F : Score B β)
  (R : ℕ) (r : Bool) (s : Rule)

def after (a : Fin B) (d : Env B β) :=
  restart g (down T sel r) (returnTo g sel F R s) R 2 a d

theorem inside_mean :
    paid (down (pull g T) (read g sel) r) (back (read g sel) (pay g F) R s) R 2 =
    amount (read g (down T sel r)) (pay g (after g T sel F R r s)) := by
  rw [sample_paid,pull_down,lift_back,lift_run]
  rfl

theorem back_split (a : Fin B) (d : Env B β) :
    returnTo g sel F R (low r) a d - returnTo g sel F R (high r) a d =
      ∑ i ∈ range R, 𝔼 y : Coins B α,
        (forward g sel F R r i (low r) d (g ∘ y) -
         forward g sel F R r i (high r) d (g ∘ y)) := by
  simp only [returnTo,forward]
  cases sel d with
  | none => simp
  | some b => exact replace g sel F R r b d

def insideSlot (a : Fin B) (d : Env B β) (j i : ℕ) : ℝ :=
  𝔼 x : Coins B α, 𝔼 y : Coins B α,
    (insideTest g T sel F R r i (low r) a j d (g ∘ x) (g ∘ y) -
     insideTest g T sel F R r i (high r) a j d (g ∘ x) (g ∘ y))

theorem insideSlot_eq (a : Fin B) (d : Env B β) :
    (∑ j ∈ range R, ∑ i ∈ range R, insideSlot g T sel F R r a d j i) =
    if down T sel r d = some a then
      after g T sel F R r (low r) a d - after g T sel F R r (high r) a d else 0 := by
  by_cases h : down T sel r d = some a
  · rw [ite_eq_left h,after,after,restart,restart,same_gate]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [insideSlot,insideTest,h,↓reduceIte,step,mul_expect,← expect_sum_comm]
    refine expect_congr rfl fun x _ ↦ ?_
    unfold attempt
    cases trial (down T sel r) a 2 d (g ∘ x) with
    | none => simp
    | some e =>
      simp only [Option.elim_some,← mul_sub,← mul_expect,← mul_sum,back_split]
      rw [expect_sum_comm]
      rfl
  simp [insideSlot, insideTest,h]

theorem inside_sum :
    nested (pull g T) (read g sel) (pay g F) R r =
      ∑ a, ∑ j ∈ range R, ∑ i ∈ range R,
        𝔼 w : Coins B α, insideSlot g T sel F R r a (plain (g ∘ w)) j i := by
  rw [nested,inside_mean,inside_mean,amount,amount,← expect_sub_distrib]
  simp_rw [← expect_sum_comm]
  refine expect_congr rfl fun w _ ↦ ?_
  simp only [insideSlot_eq,read,pay,Function.comp_apply,encode_plain]
  cases down T sel r (plain (g ∘ w)) <;> simp

end BeeKEMVariants.Dynamic.Replay
end
