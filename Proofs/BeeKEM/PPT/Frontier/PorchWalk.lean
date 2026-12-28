module

public import Proofs.BeeKEM.PPT.Frontier.IntakeFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Live Live.Wide Live.Wide.Select
open Intake

variable {P : Suite} {n m : Nat}

def blank (pk : User m → P.PK) (sk : User m → P.SK) (x : User m) :
    Phase.Answer (User m) P n :=
  .inl (.snapshot ⟨∅,0,none,[],[(pk x,sk x)]⟩)

def walk (pk : User m → P.PK) (sk : User m → P.SK) :
    Strategy (User m) (Phase.Answer (User m) P n) → User m → Bool
  | .ask (.compromise x) f => fun j ↦ decide (j ≠ x) && walk pk sk (f (blank pk sk x)) j
  | _ => fun _ ↦ true

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
