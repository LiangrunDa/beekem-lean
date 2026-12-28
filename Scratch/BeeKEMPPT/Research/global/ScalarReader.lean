import Scratch.BeeKEMPPT.ScalarMean
import Proofs.BeeKEM.PPT.Frontier.Fields

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

abbrev Test := ℕ × Word × Word × Word × Word × Word × Word × Word

abbrev code : Test ↪ Word :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits
    (encProd encBits (encProd encBits (encProd encBits encBits))))))

abbrev Time (Z : Test → Bool) := ComputableInPolyTime Z code encBool

variable {P : ℕ → Suite} {bits : ℕ → ℕ}

def observe (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (z : ℕ)
    (ω : Word) : Record.Observe (P z) := fun a f p q ct u =>
  if Z (z,ω,Fields.pairCode S W z a,W.pk z f,W.pk z p,W.pk z q,W.ct z ct,List.ofFn (S.enc z u))
  then 1 else 0

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar
