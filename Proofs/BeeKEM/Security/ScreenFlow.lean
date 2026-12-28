module

public import Proofs.BeeKEM.Security.ScreenTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Screen

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

variable (known : P.PK → Bool) (out : Public.Root U P → Bits n)

theorem reading (r : Request U) (j : Nat) (a : Public.Frame U P)
    (f g : Archive.Response U P n → Public.Program U P n T)
    (pre : ∀ y, Prefix ((f y).fill out) ((g y).fill out)) :
    Prefix ((Public.reading r j a f).fill out) ((Public.reading r j a g).fill out) := by
  unfold Public.reading
  split
  · exact pre _
  · exact pre _
  · split
    · exact .ask _ _ _ fun _ ↦ pre _
    · exact .reveal _ _ fun _ ↦ pre _

variable [DecidableEq U]

theorem script (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (j : Nat) (save : Transcript U → T) (a : Strategy U (Archive.Response U P n)) :
    Prefix ((I.script k s j save a).fill out) ((I.script k s j save (guard known a)).fill out) := by
  induction a generalizing j s save with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [guard, Public.Inputs.script, Public.Inputs.script]
    dsimp only
    apply reading
    intro y
    split
    · exact ih y _ _ _
    · exact .stop _ _

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (A : Game.Player U (Archive.Response U P n)) (x : Ω)

def view (p : ReadTree.Policy (Bits n)) :=
  (D.derivedView f (fun _ ↦ A) k x).eval p

theorem simulate (p : ReadTree.Policy (Bits n)) :
    ∃ y, view D f k A x p =
        Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x, y)) ∧
      view D f k (player known A) x p =
        Public.visible ((D.derived f).game.run (player known A) k (fun _ ↦ false) (x, y)) := by
  let I := D.publicInputs x
  let v := fun p ↦ f x p.op (D.rootOutput x p)
  have pre : Prefix ((I.tree A k).fill v) ((I.tree (player known A) k).fill v) :=
    script known v I k (none, ∅) 0 id (A (.inl (.ready I.initial)))
  obtain ⟨y, l, r⟩ := pre.realize p (I.tree_fresh v k A) (I.tree_fresh v k (player known A))
  refine ⟨y, ?_⟩
  rw [D.derived_tree, D.derived_tree]
  exact ⟨l, r⟩

theorem view_iff (test : Transcript U → Prop) (positive : ∀ t, test t → t.guess = true)
    (covered : ∀ y, test (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) →
      Listed known (Archive.snapshots D k (x,y) (fun _ ↦ false)
        (D.adapt f k x (fun _ ↦ false) A)))
    (p : ReadTree.Policy (Bits n)) :
    test (view D f k A x p) ↔ test (view D f k (player known A) x p) := by
  obtain ⟨y, left, right⟩ := simulate known D f k A x p
  rw [left, right]
  exact derived known D k (x,y) (fun _ ↦ false) f A (fun t ↦ test (Public.visible t))
    (fun t h ↦ positive (Public.visible t) h) (covered y)

end Proofs.BeeKEM.Security.Live.Screen
