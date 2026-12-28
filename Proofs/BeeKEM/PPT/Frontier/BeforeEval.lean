module

public import Proofs.BeeKEM.PPT.Frontier.BeforeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Before

variable {U : Type} {P : Suite} {n : Nat}

def response (out : Public.Root U P → Bits n)
    (p : ReadTree.Policy (Bits n)) (r : Request U) (j : Nat) (a : Public.Frame U P) :
    Controller.Reply n (Live.Reply U P) :=
  a.reply.map id (Option.map fun w ↦
    match r with
    | .challenge .. => p (w.op - 1) j (out w)
    | _ => out w)

private theorem step (out : Public.Root U P → Bits n)
    (p : ReadTree.Policy (Bits n)) (r : Request U) (j : Nat) (a : Public.Frame U P)
    (go : Controller.Reply n (Live.Reply U P) → Public.Program U P n (Transcript U)) :
    ((Public.reading r j a go).fill out).eval p =
      ((go (response out p r j a)).fill out).eval p := by
  cases eq : a.reply with
  | inl => simp [Public.reading, response, eq]
  | inr reply =>
    cases reply with
    | none => simp [Public.reading, response, eq]
    | some w =>
      cases r <;> simp [Public.reading, response, eq, Public.Program.fill, ReadTree.eval]

variable [DecidableEq U]

def play (out : Public.Root U P → Bits n) (p : ReadTree.Policy (Bits n))
    (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (j : Nat) :
    Strategy U (Controller.Reply n (Live.Reply U P)) → Transcript U
  | .stop b => ⟨Public.graph s, [], b, false⟩
  | .ask r next =>
    let a := I.plain k s r
    (play out p I k a.state (j+r.cost) (next (response out p r j a))).record r a

theorem eval (out : Public.Root U P → Bits n) (p : ReadTree.Policy (Bits n))
    (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (j : Nat)
    (save : Transcript U → Transcript U)
    (a : Strategy U (Controller.Reply n (Live.Reply U P))) :
    ((I.script k s j save a).fill out).eval p = save (play out p I k s j a) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    rw [Public.Inputs.script, play]
    dsimp only
    rw [step, ih]

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
