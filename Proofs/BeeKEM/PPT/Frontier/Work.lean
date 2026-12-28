module

public import Proofs.BeeKEM.PPT.Frontier.Accept

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live.Phase.Learning.Meter (Generator)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle Oracle.RandomBits

variable {P : Nat → Suite} {bits : Nat → Nat} {X : Nat → Type} {G : ∀ z, Generator (X z)}

abbrev Step := ((Nat × Nat) × Word) × Word → Bool

def StepTime (f : Step) : Prop :=
  ComputableInPolyTime f (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool

def KeyWork (src : Source G) (E : KeyEncoding P)
    (F : ∀ z, Nat → X z → Atomic.Key (P z)) : Prop :=
  ∃ f, StepTime f ∧ ∀ z k i x,
    f (((z,k),E z x),src.code z ((G z).get i)) = (F z k ((G z).get i) x).value

def RootWork (src : Source G) (E : RootEncoding P bits)
    (F : ∀ z, Nat → X z → Atomic.Output (P z) (bits z)) : Prop :=
  ∃ f, StepTime f ∧ ∀ z k i x b,
    f (((z,k),E z x b),src.code z ((G z).get i)) = (F z k ((G z).get i) x b).value

def pairOf (S : Setup P bits) (z : Nat) (c : Atomic.Cipher (P z)) : Word × Word :=
  match c.value with
  | .stop _ => (message S z (S.fill z),message S z (S.fill z))
  | .ask l r _ => (message S z r,message S z l)

def bitOf {D : Suite} (c : Atomic.Cipher D) (y : D.CT) : Bool :=
  match c.value with
  | .stop b => b
  | .ask _ _ finish => (finish y).value

def CipherWork (src : Source G) (S : Setup P bits) (E : CTEncoding P)
    (F : ∀ z, Nat → X z → Atomic.Cipher (P z)) : Prop :=
  ∃ (f : (Nat × Nat) × Word → Word × Word) (g : Step),
    ComputableInPolyTime f (encProd (encProd encUnary encUnary) encBits)
      (encProd encBits encBits) ∧ StepTime g ∧
    (∀ z k i, f ((z,k),src.code z ((G z).get i)) = pairOf S z (F z k ((G z).get i))) ∧
    (∀ z k i y, g (((z,k),E z y),src.code z ((G z).get i)) = bitOf (F z k ((G z).get i)) y)

theorem Source.count_time {A : Nat → Type} (src : Source G) (F : ∀ z, Nat → X z → A z) :
    ComputableInPolyTime (coinCount (programs G F)) (encProd encUnary encUnary) encUnary :=
  (ComputableInPolyTime.binary_clog_two.comp src.size).comp
    (ComputableInPolyTime.fst encUnary encUnary)

def Source.wrap (src : Source G) (f : Step) (k : Nat) : PPT.Reader :=
  fun x ↦ if ofBits x.2 < (G x.1.1).width then
    f (((x.1.1,k),x.1.2),src.read (x.1.1,ofBits x.2)) else false

theorem Source.wrap_time (src : Source G) {f : Step} (hf : StepTime f) :
    ComputableInPolyTime (fun a ↦ src.wrap f a.1.1.2 ((a.1.1.1,a.1.2),a.2))
      (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool := by
  let left := encProd (encProd encUnary encUnary) encBits
  have front := ComputableInPolyTime.fst left encBits
  have z := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encProd encUnary encUnary) encBits).comp front)
  have j := ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd left encBits)
  have ok := ComputableInPolyTime.binary_lt' j (src.size.comp z)
  have get := src.time.comp (z.prod j)
  unfold StepTime at hf
  exact ok.ite_decide (hf.comp (front.prod get)) (.const false)

end Proofs.BeeKEM.Security.PPT.Frontier
