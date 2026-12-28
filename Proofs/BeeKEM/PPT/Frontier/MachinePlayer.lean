module

public import Proofs.BeeKEM.PPT.Frontier.MachineSpace
public import Proofs.BeeKEM.PPT.Frontier.MachineCommandBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Phase.Private Phase.Private.Window

namespace Machine

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {M n i z : Nat} {A : Type} {enc : A ↪ Word}

def decideAt (a : Program) (M : Nat) : Cell → Bool ⊕ Request (User M)
  | none => .inl false
  | some (_,s) => parse M (a.driver.move s)

def policy {R : Type} (a : Program) (M : Nat) (start reply : R → Word) :
    Actor (User M) R Cell where
  boot y := ⟨beginAt a (start y),1⟩
  move s := ⟨decideAt a M s,1⟩
  resume s y := ⟨next a s (reply y),1⟩

def raw (a : Program) (ch : Channel P bits m) (r : Nat → Nat) :
    Phase.Private.Original P bits m (fun _ ↦ Cell) r :=
  fun z t ↦ ⟨policy a (m z) (ch.initial z (toss t) []) (ch.response z),1⟩

def tagged (a : Program) (ch : Channel P bits m) (W : Wire P) (q r : Nat → Nat) :
    Phase.Private.Tagged P bits m q (fun _ ↦ Cell) r :=
  fun z t ↦ ⟨fun ids ↦ ⟨policy a (m z) (ch.initial z (toss t) (publicCode W z ids))
    (ch.response z),1⟩,1⟩

section

variable {R : Type} {a : Program} {start reply : R → Word} {s : Cell}

def Fits (a : Program) (n : Nat) : Cell → Prop
  | none => True
  | some (k,w) => k ≤ n ∧ w.length ≤ capacity a k

theorem fits_store (a : Program) (w : Word) (hi : i ≤ n) : Fits a n (store a i w) := by
  unfold store
  split
  · exact ⟨hi,by assumption⟩
  trivial

theorem fits (live : Limited (policy a M start reply) start reply n i s) :
    Fits a n s := by
  induction live with
  | boot y le => exact fits_store a _ le
  | @after j s req past go y short ih =>
    match s with
    | none => trivial
    | some (k,w) => exact fits_store a _ (max_le ih.1 short)

theorem size (live : Limited (policy a M start reply) start reply n i s) (hz : z ≤ n) :
    (memory z s).length ≤ space a n := by
  match s with
  | none =>
    simp only [memory,modeState,maybeCode,absent,TreeStack.size_pair,TreeStack.size_unary,
      List.length_nil,space]
    omega
  | some (k,w) =>
    have ok := fits live
    have eq : store a k w = some (k,w) := ite_eq_left ok.2
    rw [← eq]
    exact store_size a w hz ok.1

end

end Machine

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
