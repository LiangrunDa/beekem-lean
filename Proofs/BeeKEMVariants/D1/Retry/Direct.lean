module

public import Proofs.BeeKEMVariants.D1.Retry.Test

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators

variable {B : ℕ} {α β : Type} [Fintype α] [Nonempty α]
variable (g : α → β) (T : Tree B β) (sel : Select B β) (F : Score B β)
  (R : ℕ) (r : Bool) (s : Rule)

def Quiet : Prop :=
  ∀ b d, T.edge r b d = .skip →
    restart g sel F R (low r) b d = restart g sel F R (high r) b d

def front (b : Fin B) (d : Env B β) : ℝ :=
  if (T.edge r b d).inner = none then restart g sel F R s b d else 0

theorem outside_mean :
    outside (pull g T) (read g sel) (pay g F) R r s =
      amount (read g sel) (pay g (front g T sel F R r s)) := by
  let G : Score B α := fun b d ↦
    if ((pull g T).edge r b d).inner = none then
      run (read g sel) (pay g F) R s b d else 0
  have same : G = pay g (front g T sel F R r s) := by
    funext b d
    simp only [G,lift_run]
    rfl
  rw [← same, ← by_prefix]
  · rfl
  intro j d y
  simp only [G,Tree.fixed,run_prefix]

def directSlot (b q : Fin B) (d : Env B β) (i : ℕ) : ℝ :=
  𝔼 y : Coins B α, (directTest g T sel F R r i (low r) b q d (g ∘ y) -
                      directTest g T sel F R r i (high r) b q d (g ∘ y))

theorem directSlot_eq (b q : Fin B) (d : Env B β) :
    (∑ i ∈ range R, directSlot g T sel F R r b q d i) =
    if keyed T sel r b q d then
      restart g sel F R (low r) b d - restart g sel F R (high r) b d else 0 := by
  by_cases k : keyed T sel r b q d
  · simp only [directSlot, directTest, k, ↓reduceIte]
    exact (replace g sel F R r b d).symm
  simp [directSlot, directTest,k]

theorem direct_sum (quiet : Quiet g T sel F R r) :
    direct (pull g T) (read g sel) (pay g F) R r =
    ∑ b, ∑ q, ∑ i ∈ range R,
      𝔼 w : Coins B α, directSlot g T sel F R r b q (plain (g ∘ w)) i := by
  rw [direct, outside_mean, outside_mean, amount, amount, ← expect_sub_distrib]
  simp_rw [← expect_sum_comm]
  refine expect_congr rfl fun w _ ↦ ?_
  simp only [directSlot_eq,read,pay,Function.comp_apply,encode_plain]
  cases h : sel (plain (g ∘ w)) with
  | none =>
    have no (i j : Fin B) : ¬keyed T sel r i j (plain (g ∘ w)) :=
      fun k ↦ by simpa [h] using ((keyed_iff _).mp k).2
    simp [no]
  | some j =>
    simp only [Option.elim_some]
    rw [sum_eq_single j]
    · cases c : T.edge r j (plain (g ∘ w)) with
      | skip => simp [keyed,front,c,Child.inner,quiet _ _ c]
      | leaf a => simp [front,c,Child.inner,keyed,h]
      | fork a => simp [front,c,Child.inner,keyed]
    · intro b _ ne
      have no (q : Fin B) : ¬keyed T sel r b q (plain (g ∘ w)) :=
        fun k ↦ ne (Option.some.inj (((keyed_iff _).mp k).2.symm.trans h))
      simp [no]
    · simp

end BeeKEMVariants.Dynamic.Replay
end
