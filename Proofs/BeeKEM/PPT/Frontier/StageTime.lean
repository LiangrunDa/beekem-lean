module

public import Proofs.BeeKEM.PPT.Frontier.Stage
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.RealizePPT

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

theorem calibrate_time {σ : Type} {state : σ ↪ Word} {bound : ℕ → ℕ}
    {ref : Bool → ℕ → ℕ → ProbComp Bool} {A : ℕ → ℕ → Stage σ}
    (hb : ComputableInPolyTime bound encUnary encUnary)
    (hr : ∀ b, IsPPTOn (encProd encUnary encUnary) encBool (fun x ↦ ref b x.1 x.2))
    (ha : StageTime state A) :
    TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool (encProd encUnary state)
      (fun z ↦ calibrate (bound z) (fun b ↦ ref b z) (A z)) := by
  constructor
  · have first := ha.first
    realize_ppt [calibrate]
  · have last := ha.last
    have real := hr true
    have ideal := hr false
    realize_ppt [calibrate]

end Proofs.BeeKEM.Security.PPT.Frontier
