module

public import Proofs.BeeKEM.Security.LiveDerivedAdapt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω T : Type} {P : Suite} {n : Nat}

namespace Public

variable (out : Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)

def responseAt (j : Nat) (r : Request U) (a : Frame U P) : Controller.Reply n (Reply U P) :=
  a.reply.map id (Option.map fun p ↦
    match r with
    | .challenge .. => if w j then out p else t j
    | _ => out p)

theorem reading_eval (r : Request U) (j : Nat) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T) :
    ((reading r j a go).fill out).eval (Controller.schedule w t) =
      ((go (responseAt out t w j r a)).fill out).eval (Controller.schedule w t) := by
  cases eq : a.reply with
  | inl => simp [reading, responseAt, eq]
  | inr reply =>
    cases reply with
    | none => simp [reading, responseAt, eq]
    | some p =>
      cases r <;>
        simp [reading, responseAt, eq, Program.fill, ReadTree.eval, Controller.schedule]

variable [DecidableEq U] (I : Inputs U P) (g : Nat → Bits n → Bits n) (k : Nat)
    (s : State U P) (j : Nat)

theorem relay_eq (r : Request U) :
    let a := I.plain k s r
    relay g r (w j) a.op (responseAt out t w j r a) =
      responseAt (fun p ↦ g p.op (out p)) t w j r a := by
  have bound := I.addressed k s r
  dsimp only
  cases y : (I.plain k s r).reply with
  | inl => cases r <;> simp [responseAt, y, relay]
  | inr reply =>
    cases reply with
    | none => cases r <;> simp [responseAt, y, relay]
    | some p =>
      have same := bound p y
      cases r with
      | challenge => cases world : w j <;> simp [responseAt, y, relay, world, same]
      | reveal => simp [responseAt, y, relay, same]
      | _ => contradiction

theorem redirect_eval (a : Strategy U (Controller.Reply n (Reply U P)))
    (save : Transcript U → T) :
    ((I.script k s j save (redirect I g k w s j a)).fill out).eval (Controller.schedule w t) =
      ((I.script k s j save a).fill fun p ↦ g p.op (out p)).eval (Controller.schedule w t) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    rw [redirect, Inputs.script, Inputs.script]
    dsimp only
    rw [reading_eval, reading_eval, relay_eq]
    exact ih _ _ _ _

end Public

namespace Data

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (x : Ω) (t : Nat → Bits n) (w : Nat → Bool)

theorem derived_tree :
    Public.visible ((D.derived f).game.run A k w (x,t)) =
      (((D.publicInputs x).tree A k).fill
        (fun p ↦ f x p.op (D.rootOutput x p))).eval (Controller.schedule w t) := by
  rw [D.adapt_run, ← D.controller.tree_eval k x _ t w, ← Public.mapResult_eval Public.visible,
    ← D.tree_project]
  exact Public.redirect_eval (D.rootOutput x) t w (D.publicInputs x) (f x) k (none, ∅) 0
    (A (.inl (.ready (D.initial x)))) id

theorem derived_accept (b : Bool) :
    Game.Accept k b ((D.derived f).game.run A k w (x,t)) ↔
      Game.Accept k b ((((D.publicInputs x).tree A k).fill
        (fun p ↦ f x p.op (D.rootOutput x p))).eval (Controller.schedule w t)) := by
  rw [← D.derived_tree]
  rfl

end Data
end Proofs.BeeKEM.Security.Live
