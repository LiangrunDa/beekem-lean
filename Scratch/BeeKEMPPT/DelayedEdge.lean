import Scratch.BeeKEMPPT.SingleRetry

/-!
A retained attempt can be scored or rejected. An inactive success is accounted
for in the retry rate, even if it is removed from a signed comparison.
-/

noncomputable section
namespace BeeKEM.Retry.Delayed

open Finset
open scoped BigOperators

variable {A X : Type} [Fintype A] [Nonempty A]

def part (u : A → Option X) (active : X → Bool) (f : X → ℝ) :=
  step u (fun x => if active x then f x else 0) 0

def idle (u : A → Option X) (active : X → Bool) (f : X → ℝ) :=
  step u (fun x => if active x then 0 else f x) 0

variable (u v : A → Option X) (on off : X → Bool) (f g : X → ℝ)

omit [Nonempty A] in
theorem split :
    step u f 0 = part u on f + idle u on f := by
  unfold step part idle
  simp only [step, ← expect_add_distrib]
  refine expect_congr rfl fun a _ => ?_
  cases h : u a with
  | none => simp
  | some x => cases k : on x <;> simp [k]

def loss (u : A → Option X) (active : X → Bool) (f : X → ℝ) :=
  part u active (fun x => 1 - f x)

omit [Nonempty A] in
theorem part_add_loss : part u on f + loss u on f = part u on (fun _ => 1) := by
  unfold loss part step
  rw [← expect_add_distrib]
  refine expect_congr rfl fun a _ => ?_
  cases h : u a with
  | none => simp
  | some x => cases k : on x <;> simp [k]

variable (same : idle u on f = idle v off g)
    (rate : idle u on (fun _ => 1) = idle v off (fun _ => 1))

include same rate in
theorem step_diff (c : ℝ) :
    step u f c - step v g c =
      (1 - c) * (part u on f - part v off g) -
        c * (loss u on f - loss v off g) := by
  rw [step_eq u f c, step_eq v g c, split u on f, split v off g, same, mass, mass,
    split u on (fun _ => 1), split v off (fun _ => 1), rate,
    ← part_add_loss u on f, ← part_add_loss v off g]
  ring
