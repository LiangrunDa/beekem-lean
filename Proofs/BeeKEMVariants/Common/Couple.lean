module

public import Proofs.BeeKEMVariants.Common.Rows
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace BeeKEMVariants

open Proofs.BeeKEM.Security.IdealSecret
open scoped BigOperators

variable {N n : ℕ} {K : Type}

abbrev Words (N n : ℕ) := Row N n × Row N n × Row N n

def slide (i : Fin N) (w : Words N n) : Words N n :=
  (Function.update w.1 i (w.2.1 i), Function.update w.2.1 i (w.1 i),
    fun e ↦ xor (w.2.1 i) (xor (w.1 i) (w.2.2 e)))

@[simp] theorem xor_cancel (a b : Bits n) : xor a (xor a b) = b := by
  funext j
  simp [xor]

theorem slide_twice (i : Fin N) : Function.Involutive (slide (n := n) i) := by
  rintro ⟨w,v,u⟩
  simp [slide]

def swapWords (i : Fin N) : Equiv.Perm (Words N n) :=
  ⟨slide i, slide i, slide_twice i, slide_twice i⟩

def masked (sk : Fin N → K) (p : Fin N → Row N n) (i : Fin N)
    (t : ℕ) (w : Words N n) : Tape (Fin N) K (Bits n) :=
  world sk (Function.update p i w.2.2) w.1 w.2.1 t

theorem unread_mask (sk : Fin N → K) (p : Fin N → Row N n) (i : Fin N) (w : Words N n)
    (a : Port (Fin N)) (h : a ≠ .reveal i) :
    (masked sk p i (i.val+1) w).read a =
      (masked sk p i i.val (swapWords i w)).read a := by
  rw [show swapWords i w = slide i w from rfl]
  cases a with
  | expose => rfl
  | header j e =>
    by_cases eq : j = i
    · subst j
      simp [masked, Tape.read, world, slide]
    simp [masked, Tape.read, world, slide, eq]
  | challenge j =>
    by_cases eq : j = i
    · subst j
      simp [masked, Tape.read, world, slide]
    simp [masked, Tape.read, world, slide, eq, show j ≤ i ↔ j < i by omega]
  | reveal j =>
    have ne : j ≠ i := by simpa using h
    simp [masked, Tape.read, world, slide, ne]

def SoundReads (R : Eval N n K) : Prop := ∀ d, (R d).Valid

theorem masked_eq {R : Eval N n K} (loc : LocalRead R) (ok : SoundReads R)
    (sk : Fin N → K) (p : Fin N → Row N n) (i : Fin N) :
    (𝔼 w : Words N n, (R (masked sk p i (i.val+1) w)).line i) =
      𝔼 w : Words N n, (R (masked sk p i i.val w)).line i :=
  Fintype.expect_equiv (swapWords i) _ _ fun w ↦
    loc.mask (unread_mask sk p i w) (ok _) (ok _)

end BeeKEMVariants
