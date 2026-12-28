module

public import Proofs.BeeKEM.PPT.Words

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open IdealSecret Oracle
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits : Nat → Nat}

def width {A : Nat → Type} (p : RandomBits.Unary.Tests A) (z : Nat) : Nat := (p z).width

def KeyCorrect (E : KeyEncoding P) (a : KeyTests P) (f : Reader) : Prop :=
  ∀ z y t, f ((z,E z y), List.ofFn t) = (a z).run (fun c x ↦ (c x).value) (t,y)

def RootCorrect (E : RootEncoding P bits) (a : OutputTests P bits) (f : Reader) : Prop :=
  ∀ z pk x t, f ((z,E z pk x), List.ofFn t) =
    (a z).run (fun c (y : (P z).PK × Bits (bits z)) ↦ (c y.1 y.2).value) (t,pk,x)

variable (S : Setup P bits)

def messages (a : CipherTests P) (z : Nat) (t : Bits (width a z)) : Word × Word :=
  let pad := message S z (S.fill z)
  match ((a z).read t).value with
  | none => (pad,pad)
  | some c =>
    match c.value with
    | .stop _ => (pad,pad)
    | .ask l r _ => (message S z r, message S z l)

def verdict (a : CipherTests P) (z : Nat) (t : Bits (width a z)) (y : (P z).CT) : Bool :=
  match ((a z).read t).value with
  | none => false
  | some c =>
    match c.value with
    | .stop b => b
    | .ask _ _ finish => (finish y).value

structure CipherCorrect (E : CTEncoding P) (a : CipherTests P) (f : Prepare) (g : Finish) : Prop where
  request : ∀ z t, (f (z,List.ofFn t)).1 = messages S a z t
  reply : ∀ z t y, g (z,(f (z,List.ofFn t)).2,E z y) = verdict a z t y

end Proofs.BeeKEM.Security.PPT
