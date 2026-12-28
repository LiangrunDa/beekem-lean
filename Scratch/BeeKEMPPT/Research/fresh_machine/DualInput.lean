import Proofs.BeeKEM.PPT.Frontier.Engine

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

open PPT Cslib Turing.MultiTapeTM

abbrev Input := ℕ × ℕ × ℕ × Word × Word × Word × Word × Bool × Word × Word

def encoding : Input ↪ Word :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits
    (encProd encBits (encProd encBits (encProd encBool (encProd encBits encBits))))))))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual
