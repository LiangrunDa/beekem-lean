module

public import Proofs.BeeKEM.Security.ScreenRun
public import Proofs.BeeKEM.Security.WideExportFresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Screen

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

abbrev Tree (n : Nat) (T : Type) := ReadTree (Bits n) T

inductive Prefix : Tree n T → Tree n V → Prop where
  | stop (a : Tree n T) (v : V) : Prefix a (.stop v)
  | reveal (i : Nat) (z : Bits n) {f : Bits n → Tree n T} {g : Bits n → Tree n V}
      (next : ∀ x, Prefix (f x) (g x)) : Prefix (.reveal i z f) (.reveal i z g)
  | ask (i j : Nat) (z : Bits n) {f : Bits n → Tree n T} {g : Bits n → Tree n V}
      (next : ∀ x, Prefix (f x) (g x)) : Prefix (.ask i j z f) (.ask i j z g)

abbrev Fresh (d : Tree n T) (free : Nat → Prop) :=
  d.Fresh (fun _ j ↦ j) free

abbrev ideal (t : Nat → Bits n) := ReadTree.indexed (fun _ j ↦ j) t

variable (p : ReadTree.Policy (Bits n)) {a : Tree n T} {b : Tree n V} {free : Nat → Prop}

theorem realize (fresh : Fresh a free) : ∃ t, a.eval p = a.eval (ideal t) := by
  induction a generalizing free with
  | stop => exact ⟨fun _ ↦ fun _ ↦ false, rfl⟩
  | reveal i z _ ih => exact ih z (fresh z)
  | ask i j z f ih =>
    let y := p i j z
    obtain ⟨t, eq⟩ := ih y (fresh.2 y)
    refine ⟨Function.update t j y, ?_⟩
    rw [ReadTree.eval, ReadTree.eval,
      show ideal (Function.update t j y) i j z = y from Function.update_self _ _ _]
    exact eq.trans ((fresh.2 y).congr (fun i h ↦ (Function.update_of_ne h.2 _ _).symm))

theorem Prefix.realize (pre : Prefix a b) (fa : Fresh a free) (fb : Fresh b free) :
    ∃ t, a.eval p = a.eval (ideal t) ∧ b.eval p = b.eval (ideal t) := by
  induction pre generalizing free with
  | stop a v =>
    obtain ⟨t, eq⟩ := Screen.realize p fa
    exact ⟨t, eq, rfl⟩
  | reveal i z _ ih => exact ih z (fa z) (fb z)
  | ask i j z _ ih =>
    let y := p i j z
    obtain ⟨t, left, right⟩ := ih y (fa.2 y) (fb.2 y)
    refine ⟨Function.update t j y, ?_⟩
    simp only [ReadTree.eval,
      show ideal (Function.update t j y) i j z = y from Function.update_self _ _ _]
    exact ⟨left.trans ((fa.2 y).congr (fun _ h ↦ (Function.update_of_ne h.2 _ _).symm)),
      right.trans ((fb.2 y).congr (fun _ h ↦ (Function.update_of_ne h.2 _ _).symm))⟩

end Proofs.BeeKEM.Security.Live.Screen
