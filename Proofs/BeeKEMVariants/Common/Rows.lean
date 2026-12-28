module

public import Proofs.BeeKEMVariants.Common.Access
public import Proofs.BeeKEM.Security.IdealSecret
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

namespace BeeKEMVariants

open Proofs.BeeKEM.Security.IdealSecret

variable {N n : ℕ} {K : Type}

abbrev Row (N n : ℕ) := Fin N → Bits n

def xor (a b : Bits n) : Bits n := fun j ↦ a j ^^ b j

def world (sk : Fin N → K) (pads : Fin N → Row N n) (J I : Row N n)
    (t : ℕ) : Tape (Fin N) K (Bits n) where
  secret := sk
  box i e := xor (J i) (pads i e)
  test i := if i.val < t then J i else I i
  real := J

def mix (pads : Fin N → Row N n) (i : Fin N) (u : Row N n)
    (l : ℕ) (j e : Fin N) : Bits n :=
  if j = i ∧ e.val < l then u e else pads j e

@[simp] theorem mix_zero (p : Fin N → Row N n) (i : Fin N) (u : Row N n) :
    mix p i u 0 = p := by
  funext j e
  simp [mix]

@[simp] theorem mix_end (p : Fin N → Row N n) (i : Fin N) (u : Row N n) :
    mix p i u N = Function.update p i u := by
  funext j e
  by_cases h : j = i
  · subst j
    simp [mix, e.isLt]
  simp [mix, h]

abbrev Eval (N n : ℕ) (K : Type) := Tape (Fin N) K (Bits n) → Leaf (Fin N)

namespace LocalRead

variable {R : Eval N n K} (loc : LocalRead R) (sk : Fin N → K)
  (p : Fin N → Row N n) (J I : Row N n) (i : Fin N)

include loc

theorem row_step :
    (R (world sk p J I (i.val+1))).value - (R (world sk p J I i.val)).value =
    (R (world sk p J I (i.val+1))).line i - (R (world sk p J I i.val)).line i := by
  apply loc.gate (a := Port.challenge i) _ Leaf.value
  intro a ne
  cases a with
  | challenge j =>
    have neq : j ≠ i := fun h ↦ ne (by rw [h])
    have lt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp only [Tape.read, world, lt]
  | _ => rfl

theorem col_step (t : ℕ) (u : Row N n) (e : Fin N) :
    let a := R (world sk (mix p i u e.val) J I t)
    let b := R (world sk (mix p i u (e.val+1)) J I t)
    a.line i - b.line i = a.cell i e - b.cell i e := by
  dsimp only
  apply loc.gate (a := Port.header i e) _ (Leaf.line i)
  intro a ne
  cases a with
  | header j h =>
    have neq : j = i → h ≠ e := by simpa using ne
    have eq : j = i ∧ h.val < e.val ↔ j = i ∧ h.val < e.val+1 := by omega
    simp only [Tape.read, world, mix, eq]
  | _ => rfl

end LocalRead
end BeeKEMVariants
