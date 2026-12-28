module

public import Proofs.BeeKEM.PPT.Frontier.IntakeActualBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (rowCount splitRow)
open AllowedTargets (combine)

variable {P : Nat → Suite} {bits m q r s L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {Y : Signal P m q r s} {G : Moving.Plans m q L (Extra.width r s)}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "N" => Moving.size L H

theorem actual_correct (sound : Moving.Sound G) (z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2) :
    (actual S Y G U z k).Correct := by
  intro d x b
  let v := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
  let t := (splitRow v.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
  let J := (Notice.branch G z k t.1 t.2.1 d).expand (H z)
  have yes : ∀ tr, J.test t.2.2 tr = true → tr.guess = true :=
    sound.positive z k lo hi (Extra.join r s z (t.1,d)) t.2.1
      (finProdFinEquiv.symm t.2.2 : Fin (L z) × Fin (H z+1)).1
  simp only [actual, family, tests, plan, sheet, Moving.flexTests, Moving.flexPlan,
    Moving.flexSheet, Layers.FlexSheet.places, combine, liftIndex, Equiv.symm_apply_apply,
    Moving.site, Notice.site, cell, Moving.flexCell, Equiv.apply_symm_apply, label_val,
    Extra.expand_fix]
  refine ⟨rfl, rfl, ?_⟩
  exact observe_eq (Y z k t.1 t.2.1) d (J.policy t.2.2) (J.depth t.2.2) (J.test t.2.2)
    (Varying.positive q z) (S.fill z) k (S.pad z) t.2.1 v.2 (Layers.direction t.2.1 v.2 b)
    (Phase.Private.flexPlayer (U (Oracle.RandomBits.clipped q z k)) t.1.val z) (S.enc z) yes

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
