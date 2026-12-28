module

public import Proofs.BeeKEM.PPT.Correct
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Computational.UniformChoice
public import Proofs.BeeKEM.PPT.Frontier.Asymptotic
public import Proofs.BeeKEM.PPT.Frontier.Replay

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

abbrev Stage (σ : Type) := TwoStage Word (MessagePair Word) Word Bool σ

variable {σ : Type}

noncomputable def play (ok : Word → Bool) (send : Word → PMF Word) (A : Stage σ)
    (b : Bool) : PMF Bool :=
  (ProbComp.eval (A.choose [])).bind fun p ↦
    if ok p.1.msg₀ && ok p.1.msg₁ then
      (send (p.1.select b)).bind (fun c ↦ ProbComp.eval (A.guess p.2 c))
    else PMF.pure false

def Legal (ok : Word → Bool) (A : Stage σ) : Prop :=
  ∀ p ∈ (ProbComp.eval (A.choose [])).support, (ok p.1.msg₀ && ok p.1.msg₁) = true

def CPA (ok : Nat → Word → Bool) (send : Nat → Word → PMF Word) : Prop :=
  ∀ (σ : Type) (state : σ ↪ Word),
    Game.Indistinguishable
      (fun (A : Nat → Stage σ) z ↦ play (ok z) (send z) (A z) true)
      (fun A z ↦ play (ok z) (send z) (A z) false)
      (TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool state)

structure StageTime (state : σ ↪ Word) (A : Nat → Nat → Stage σ) : Prop where
  first : IsPPTOn (encProd encUnary encUnary) (encProd (encMessagePair encBits) state)
    (fun x ↦ (A x.1 x.2).choose [])
  last : IsPPTOn (encProd (encProd encUnary encUnary) (encProd state encBits)) encBool
    (fun x ↦ (A x.1.1 x.1.2).guess x.2.1 x.2.2)

noncomputable def calibrate (bound : Nat) (ref : Bool → Nat → ProbComp Bool)
    (A : Nat → Stage σ) : Stage (Nat × σ) where
  choose _ := do
    let k ← ProbComp.sampleDyadicIndex bound
    let p ← (A k).choose []
    return (p.1,k,p.2)
  guess s c := calibratedTest (ref true s.1) (ref false s.1) ((A s.1).guess s.2 c)

end Proofs.BeeKEM.Security.PPT.Frontier
