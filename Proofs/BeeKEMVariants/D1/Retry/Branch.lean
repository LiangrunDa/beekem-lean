module

public import Proofs.BeeKEMVariants.D1.Retry.Replay

/-! Splitting an adjacent pair of rules by the actual child's birth type. -/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators
variable {B : ℕ} {α : Type}

inductive Child (B : ℕ) where
  | skip
  | leaf (a : Fin B)
  | fork (a : Fin B)

def Child.inner : Child B → Option (Fin B)
  | .fork a => some a
  | _ => none

/-- Child references are fixed before sampling at the parent. -/
structure Tree (B : ℕ) (α : Type) where
  edge : Bool → Fin B → Env B α → Child B
  fixed : ∀ r b d s y, edge r b (start d b s y) = edge r b d

def low (r : Bool) : Rule := if r then 1 else 0
def high (r : Bool) : Rule := if r then 2 else 1

variable (T : Tree B α) (sel : Select B α) (F : Score B α) (R : ℕ)
  (r : Bool) (s : Rule)

def down : Select B α := fun d ↦ (sel d).bind fun b ↦ (T.edge r b d).inner

variable [Fintype α] [Nonempty α]

def back : Score B α := fun _ d ↦ (sel d).elim 0 (fun b ↦ run sel F R s b d)

theorem back_bounds (hF : Bounded F) : Bounded (back sel F R s) := by
  intro a d
  unfold back
  cases sel d with
  | none => simp
  | some b => exact run_bound s sel F R hF b d

def outside : ℝ :=
  ∑ b, 𝔼 x : Coins B α, chance sel b (plain x) *
    (if (T.edge r b (plain x)).inner = none then run sel F R s b (plain x) else 0)

theorem move :
    paid sel F R s = outside T sel F R r s + amount (down T sel r) (back sel F R s) := by
  let G : Score B α := fun b d ↦
    (T.edge r b d).inner.elim 0 (fun _ ↦ run sel F R s b d)
  have fixed : ∀ j d y, G j (start d j 0 y) = G j d := by
    intro j d y
    simp only [G, T.fixed, run_prefix]
  have shift : amount (down T sel r) (back sel F R s) = amount sel G := by
    refine expect_congr rfl fun x _ ↦ ?_
    simp only [down, back, G]
    cases sel (plain x) <;> simp
  rw [shift, ← by_prefix sel G fixed, outside, paid, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← expect_add_distrib]
  refine expect_congr rfl fun x _ ↦ ?_
  simp only [G]
  cases (T.edge r b (plain x)).inner <;> simp

def direct : ℝ := outside T sel F R r (low r) - outside T sel F R r (high r)

def nested : ℝ :=
  paid (down T sel r) (back sel F R (low r)) R 2 -
  paid (down T sel r) (back sel F R (high r)) R 2

theorem branch :
    paid sel F R (low r) - paid sel F R (high r) =
      direct T sel F R r + nested T sel F R r +
      (gap (down T sel r) (back sel F R (low r)) R -
       gap (down T sel r) (back sel F R (high r)) R) := by
  rw [move T sel F R r (low r), move T sel F R r (high r)]
  unfold direct nested gap
  ring

end BeeKEMVariants.Dynamic.Replay
end
