module

public import Proofs.BeeKEM.PPT.Frontier.IntakeMenu
public import Proofs.BeeKEM.PPT.Frontier.IntakeIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (rowCount splitRow)

variable {P : Nat → Suite} {bits m q r s L : Nat → Nat} {σ : Nat → Type}

local notation "H" => Varying.height q
local notation "N" => Moving.size L H

def actual (S : Setup P bits) (Y : Signal P m q r s)
    (G : Moving.Plans m q L (Extra.width r s)) (U : Nat → Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) : Menu (P z) (bits z) (m z) (q z) (H z)
      (rowCount q N r z) (rowCount q N (Extra.width r s) z) (Fin (2 ^ s z)) where
  small d := family Y G S U d.val z k
  wide := Moving.flexTests G S (fun j ↦ Extra.expand s (U j)) z k
  choose x :=
    let v := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
    let t := (splitRow v.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
    Y z k t.1 t.2.1
  slot x := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z)).2
  pick d x :=
    let v := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
    let t := (splitRow v.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
    (((Notice.branch G z k t.1 t.2.1 d).expand (H z)).policy t.2.2).initial
  send d := liftIndex q N r s z d

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
