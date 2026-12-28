module

public import Proofs.BeeKEM.Security.GeneralWideWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

namespace Archive

variable {U Ω : Type} {P : Suite} {n k i : Nat} {scope other : Nat → Prop}
  {tree : Public.Program U P n (Transcript U)}

def WindowTree (k : Nat) (scope : Nat → Prop) : Public.Program U P n (Transcript U) → Prop
  | .stop t => ∀ i, scope i → Screen.Accept k i t → Window t.log k (i+1)
  | .reveal _ next => ∀ z, WindowTree k scope (next z)
  | .ask p _ next => ∀ z, WindowTree k (fun i ↦ scope i ∨ i = p.op - 1) (next z)

theorem WindowTree.narrow (ok : WindowTree k scope tree) (sub : ∀ i, other i → scope i) :
    WindowTree k other tree := by
  induction tree generalizing scope other with
  | stop t => exact fun i hi ↦ ok i (sub i hi)
  | reveal _ _ ih => exact fun z ↦ ih z (ok z) sub
  | ask _ _ _ ih => exact fun z ↦ ih z (ok z) fun i hi ↦ hi.imp_left (sub i)

theorem WindowTree.eval (ok : WindowTree k scope tree) (hi : scope i)
    (out : Public.Root U P → Bits n) (policy : ReadTree.Policy (Bits n)) :
    let t := (tree.fill out).eval policy
    Screen.Accept k i t → Window t.log k (i+1) := by
  induction tree generalizing scope with
  | stop t => exact ok i hi
  | reveal _ _ ih => exact ih _ (ok _) hi
  | ask _ _ _ ih => exact ih _ (ok _) (.inl hi)

theorem WindowTree.changed (ok : WindowTree k scope tree)
    (out : Public.Root U P → Bits n) (y : Nat → Bits n)
    (diff : (tree.fill out).eval (ReadTree.cut i y) ≠
      (tree.fill out).eval (ReadTree.cut (i+1) y)) (b : Bool) :
    let t := (tree.fill out).eval (ReadTree.cut (if b then i else i+1) y)
    Screen.Accept k i t → Window t.log k (i+1) := by
  induction tree generalizing scope with
  | stop => exact (diff rfl).elim
  | reveal p _ ih => exact ih (out p) (ok _) diff
  | ask p j next ih =>
    by_cases same : p.op-1 = i
    · let pol := ReadTree.cut (if b then i else i+1) y
      exact WindowTree.eval (ok (pol (p.op-1) j (out p))) (.inr same.symm) out pol
    · have eq := ReadTree.cut_next i y _ same j (out p)
      simp only [Public.Program.fill, ReadTree.eval, ← eq] at diff
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Public.Program.fill,
        ReadTree.eval, ← eq]
      · exact ih _ (ok _) diff
      · exact ih _ (ok _) diff

variable [DecidableEq U] {A : Game.Player U (Response U P n)} {I : Public.Inputs U P}

def ReplayPolicy (I : Public.Inputs U P) (k : Nat) (A : Game.Player U (Response U P n)) : Prop :=
  WindowTree k (fun _ ↦ True) (I.tree A k)

def ActivePolicy (I : Public.Inputs U P) (k : Nat) (A : Game.Player U (Response U P n)) : Prop :=
  WindowTree k (fun _ ↦ False) (I.tree A k)

theorem ReplayPolicy.active (ok : ReplayPolicy I k A) : ActivePolicy I k A :=
  WindowTree.narrow ok fun _ h ↦ h.elim

theorem ActivePolicy.changed (ok : ActivePolicy I k A) (out : Public.Root U P → Bits n)
    (y : Nat → Bits n) (diff : ((I.tree A k).fill out).eval (ReadTree.cut i y) ≠
      ((I.tree A k).fill out).eval (ReadTree.cut (i+1) y)) (b : Bool) :
    let t := ((I.tree A k).fill out).eval (ReadTree.cut (if b then i else i+1) y)
    Screen.Accept k i t → Window t.log k (i+1) :=
  WindowTree.changed ok out y diff b

theorem ReplayPolicy.run (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (ok : ReplayPolicy (D.publicInputs ω.1) k A)
    (score : Screen.Accept k i ((D.derived f).game.run A k w ω)) :
    Window ((D.derived f).game.run A k w ω).log k (i+1) := by
  have checked := WindowTree.eval (i := i) ok trivial
    (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) (Controller.schedule w ω.2)
  dsimp only at checked
  rw [← D.derived_tree] at checked
  exact checked score

end Archive

namespace Wide.Later

variable {P : Suite} {n m q h : Nat} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (A : Player P n m) (k : Nat) (x : Draw P m q h)

theorem windowed_of_replay
    (ok : Archive.ReplayPolicy ((generate m q h hh K e).publicInputs x) k A) :
    Windowed hh K e f A k x :=
  fun _ y score ↦ Archive.ReplayPolicy.run (generate m q h hh K e) f (x,y)
    (fun _ ↦ false) ok score

theorem ready_of_replay (queries : Game.QueryBound A (q+1))
    (ok : Archive.ReplayPolicy ((generate m q h hh K e).publicInputs x) k A) :
    Ready hh K e f A k x :=
  ready_of_window hh K e f A k x queries (windowed_of_replay hh K e f A k x ok)

end Wide.Later
end Proofs.BeeKEM.Security.Live
