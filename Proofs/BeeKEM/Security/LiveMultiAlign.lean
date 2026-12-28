module

public import Proofs.BeeKEM.Security.LiveMultiMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} {P : Suite} {T : Type} {n k i : Nat}
  {roots : Public.Root U P → Prop} {A : Game.Player U (Controller.Reply n (Reply U P))}

namespace Public.Program

variable {tree : Program U P n T}

theorem All.locate_eq (covered : tree.All roots)
    {f g : ∀ p : Root U P, p.op - 1 ≠ i → Bits n}
    (off : ∀ p, roots p → ∀ h : p.op - 1 ≠ i, f p h = g p h) (t : Nat → Bits n) :
    tree.locate i f t = tree.locate i g t := by
  induction tree with
  | stop => rfl
  | reveal p _ ih | ask p _ _ ih =>
    rw [locate, locate]
    split
    · rfl
    · rename_i diff
      rw [off p covered.1 diff]
      exact ih _ (covered.2 _)

theorem All.fill_eq (covered : tree.All roots) {f g : Root U P → Bits n}
    (eq : ∀ p, roots p → f p = g p) : tree.fill f = tree.fill g := by
  induction tree with
  | stop => rfl
  | reveal p _ ih | ask p _ _ ih =>
    rw [fill, fill, eq p covered.1]
    exact congrArg _ (funext fun z ↦ ih z (covered.2 z))

theorem All.fill_offTarget (covered : tree.All roots)
    {f g : ∀ p : Root U P, p.op - 1 ≠ i → Bits n}
    (off : ∀ p, roots p → ∀ h : p.op - 1 ≠ i, f p h = g p h) (pad : Bits n) :
    tree.fill (offTarget i pad f) = tree.fill (offTarget i pad g) := by
  apply covered.fill_eq
  intro p hp
  unfold offTarget
  split
  · rfl
  · exact off p hp _

end Public.Program

variable [DecidableEq U] {I J : Public.Inputs U P}

namespace Public.Inputs

theorem FollowsRoots.script_eq {s : Public.State U P}
    {a : Strategy U (Controller.Reply n (Reply U P))} (many : I.FollowsRoots k roots s a)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (j : Nat) (save : Transcript U → T) :
    I.script k s j save a = J.script k s j save a := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    have step := I.plain_eq J (s := s) (k := k) (needs_of_admits initial patch many.1)
    rw [script, script]
    dsimp only
    rw [← step]
    exact congrArg _ <| funext fun z ↦ ih z (many.2 z) _ _

theorem Multi.tree_eq (many : I.Multi k A roots)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree) :
    I.tree A k = J.tree A k := by
  rw [tree, tree, ← initial]
  exact FollowsRoots.script_eq many initial patch 0 id

theorem Multi.locate_eq (many : I.Multi k A roots)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    {f g : ∀ p : Root U P, p.op - 1 ≠ i → Bits n}
    (off : ∀ p, roots p → ∀ h : p.op - 1 ≠ i, f p h = g p h) (t : Nat → Bits n) :
    (I.tree A k).locate i f t = (J.tree A k).locate i g t := by
  rw [← many.tree_eq initial patch]
  exact (I.tree_roots k many).locate_eq off t

end Public.Inputs

namespace Data

theorem target_congr (D : Data U Ω P n) (ω : Ω)
    (many : (D.publicInputs ω).Multi k A roots)
    (initial : (D.publicInputs ω).initial = J.initial)
    (patch : ∀ p, roots p →
      (D.publicInputs ω).patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    {other : ∀ p : Public.Root U P, p.op - 1 ≠ i → Bits n}
    (off : ∀ p, roots p → ∀ h : p.op - 1 ≠ i, D.rootOutput ω p = other p h)
    (t : Nat → Bits n) :
    D.targetRoot ω k A i t = (J.tree A k).locate i other t :=
  many.locate_eq initial patch off t

end Data
end Proofs.BeeKEM.Security.Live
