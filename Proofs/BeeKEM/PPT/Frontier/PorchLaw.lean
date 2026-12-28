module

public import Proofs.BeeKEM.PPT.Frontier.IntakeFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Live Live.Wide Intake
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.Meter (Fair Generator)

variable {P : Nat → Suite} {bits : Nat → Nat} (S : Setup P bits) (m q : Nat → Nat)
local notation "H" => Varying.height q

private theorem inventory_valid (z : Nat) (u : Fin (S.T.inventory m q H z).width)
    (j : User (m z)) :
    let pair := (S.T.inventory m q H z).get u (Wide.init j)
    (S.K z).sk pair.1 = pair.2 := by
  let e := Wide.code (m z) (q z) (H z)
  change (S.K z).sk (((S.pairs z).generator.array e).get u (Wide.init j)).1 =
    (((S.pairs z).generator.array e).get u (Wide.init j)).2
  erw [Generator.array_value]
  dsimp only
  erw [Fair.value (S.pairs z)]
  exact S.pointwise z _

theorem key_valid (Q : Nat → Nat) (z : Nat) (w : Fin (Intake.rawKey S.T bits m q H Q z).width)
    (j : User (m z)) :
    let t := (Intake.rawKey S.T bits m q H Q z).get w
    (S.K z).sk (initial (scene t.2.2.1) j) = ((scene t.2.2.1).1 (Wide.init j)).2 := by
  exact inventory_valid S m q z _ j

theorem enc_valid (Q : Nat → Nat) (z : Nat) (w : Fin (Intake.rawEnc S.T bits m q H Q z).width)
    (j : User (m z)) :
    let t := (Intake.rawEnc S.T bits m q H Q z).get w
    (S.K z).sk (initial (scene t.2.2.1.1) j) = ((scene t.2.2.1.1).1 (Wide.init j)).2 := by
  exact inventory_valid S m q z _ j

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
