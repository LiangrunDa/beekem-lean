module

public import Proofs.BeeKEM.PPT.Frontier.CutFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ScreenLog

open Live Live.Wide.Select.Levels

variable {U : Type}

def send (p : Veil.Plan U) (d : Nat) : Query U → Query U
  | .compromise x s => if (p d x).value = 0 then .create x 0 else .compromise x s
  | r => r

def project (p : Veil.Plan U) (d : Nat) : List (Query U) → List (Query U)
  | [] => []
  | r :: rs => send p d r :: project p (d+1) rs

def masked (p : Veil.Plan U) (t : Transcript U) : Transcript U :=
  {t with log := project p 0 t.log}

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ScreenLog
