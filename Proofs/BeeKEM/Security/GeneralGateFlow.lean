module

public import Proofs.BeeKEM.Security.GeneralGateRun
public import Proofs.BeeKEM.Security.GeneralGateCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Gate

open IdealSecret SingleChallenge

variable {U Ω T : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (check : Nat → P.PK → Bool) (known : P.PK → Bool)

theorem script (out : Public.Root U P → Bits n) (I : Public.Inputs U P) (k : Nat)
    (s : Public.State U P) (j : Nat) (save : Transcript U → T)
    (a : Strategy U (Archive.Response U P n)) :
    Screen.Prefix ((I.script k s j save a).fill out)
      ((I.script k s j save (guard check a)).fill out) := by
  induction a generalizing j s save with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [guard, Public.Inputs.script, Public.Inputs.script]
    dsimp only
    apply Screen.reading
    intro y
    split
    · exact ih y _ _ _
    · exact .stop _ _

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (A : Game.Player U (Archive.Response U P n)) (x : Ω)

theorem simulate (p : ReadTree.Policy (Bits n)) :
    ∃ y, Screen.view D f k A x p =
        Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y)) ∧
      Screen.view D f k (player check A) x p =
        Public.visible ((D.derived f).game.run (player check A) k (fun _ ↦ false) (x,y)) := by
  let I := D.publicInputs x
  let out := fun p ↦ f x p.op (D.rootOutput x p)
  have pre : Screen.Prefix ((I.tree A k).fill out) ((I.tree (player check A) k).fill out) :=
    script check out I k (none, ∅) 0 id (A (.inl (.ready I.initial)))
  obtain ⟨y, l, r⟩ := pre.realize p (I.tree_fresh out k A) (I.tree_fresh out k (player check A))
  refine ⟨y, ?_⟩
  rw [D.derived_tree, D.derived_tree]
  exact ⟨l, r⟩

theorem view_iff (test : Transcript U → Prop) (pos : ∀ t, test t → t.guess = true)
    (covered : ∀ y, test (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) →
      Passed check (D.derivedFinal f A k (fun _ ↦ false) (x,y)))
    (p : ReadTree.Policy (Bits n)) :
    test (Screen.view D f k A x p) ↔ test (Screen.view D f k (player check A) x p) := by
  obtain ⟨y, left, right⟩ := simulate check D f k A x p
  rw [left, right]
  exact derived check D k (x,y) (fun _ ↦ false) f A (fun t ↦ test (Public.visible t))
    (fun t h ↦ pos (Public.visible t) h) (covered y)

theorem view_both_iff (test : Transcript U → Prop) (pos : ∀ t, test t → t.guess = true)
    (covered : ∀ y, test (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) →
      Passed check (D.derivedFinal f A k (fun _ ↦ false) (x,y)))
    (listed : ∀ y, test (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) →
      Screen.Listed known (Archive.snapshots D k (x,y) (fun _ ↦ false)
        (D.adapt f k x (fun _ ↦ false) A)))
    (p : ReadTree.Policy (Bits n)) :
    test (Screen.view D f k A x p) ↔
      test (Screen.view D f k (player check (Screen.player known A)) x p) := by
  rw [commute]
  refine (view_iff check D f k A x test pos covered p).trans
    (Screen.view_iff known D f k (player check A) x test pos ?_ p)
  intro y hit
  have guess := pos _ hit
  obtain ⟨run, zs⟩ := positive check D k (x,y) (fun _ ↦ false) f A guess
  rw [run] at hit
  exact zs.symm ▸ listed y hit

end Proofs.BeeKEM.Security.Live.Gate
