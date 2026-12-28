module

public import Proofs.BeeKEM.PPT.Frontier.PorchBase
public import Proofs.BeeKEM.PPT.Frontier.PorchLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Porch

open Intake

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Survey P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

local notation "rows₀" => rowCount q N r
local notation "rows₁" => rowCount q N (Extra.width r s)
local notation "R" => Layers.width rows₀ q
local notation "R₁" => Layers.width rows₁ q

theorem Safe.replace (ok : Safe Y G) (z k : Nat) (x : Fin (R z))
    (ids : Wide.Slot (q z) → (P z).PK) (pk : User (m z) → (P z).PK)
    (sk sk' : User (m z) → (P z).SK) (i : Nat)
    (other : ∀ j, j.val+1 ≠ i → sk j = sk' j)
    (on : (actual S (projected S Y) G U z k).assigned (selectAt Y z k x ids pk sk) x i = true) :
    selectAt Y z k x ids pk sk' = selectAt Y z k x ids pk sk := by
  unfold Menu.assigned at on
  split at on
  · rename_i hit
    let j : User (m z) := ⟨i-1,hit.2⟩
    let t := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
    let g := (splitRow t.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
    let l := (finProdFinEquiv.symm g.2.2 : Fin (L z) × Fin (H z+1)).1
    refine ok z k g.1 g.2.1 ids pk sk sk' j l ?_ on
    intro u ne
    exact other u (fun eq ↦ ne (Fin.ext (show u.val = i-1 by omega)))
  contradiction

def proposal (Y : Survey P m q r s) (z k : Nat) (x : Fin (R z)) (b : Bool)
    (t : KeyTape (P z) (bits z) (m z) (q z) (H z)) (y : OneKey.Meter.Input (P z)) :=
  let j := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z)).2
  selectAt Y z k x (Function.update (Derived.tags (scene t.2.2.1)) j
    (OneKey.Meter.peer t.2.1 t.2.2 y 0)) (Menu.publicKeys t.2.2.1 t.2.1 y b)
      (fun u ↦ ((scene t.2.2.1).1 (Wide.init u)).2)

theorem aligned (ok : Safe Y G) (z k : Nat) (x : Fin (R z)) (b : Bool)
    (w : Fin (Intake.rawKey S.T bits m q H R z).width) (y : OneKey.Meter.Input (P z)) :
    let Z := actual S (projected S Y) G U z k
    let t := (Intake.rawKey S.T bits m q H R z).get w
    let d := proposal Y z k x b t y
    let e := Z.keyLabel b x t y
    Z.assigned d x t.2.1 = b ∨ Z.assigned e x t.2.1 = b → d = e := by
  let t := (Intake.rawKey S.T bits m q H R z).get w
  let Z := actual S (projected S Y) G U z k
  let pk := Menu.publicKeys t.2.2.1 t.2.1 y b
  let sk := fun i : User (m z) ↦ ((scene t.2.2.1).1 (Wide.init i)).2
  let sk' := fun i ↦ (S.K z).sk (pk i)
  let ids := Function.update (Derived.tags (scene t.2.2.1)) (Z.slot x)
    (OneKey.Meter.peer t.2.1 t.2.2 y 0)
  have agree (j : User (m z)) (ne : b = false ∨ j.val+1 ≠ t.2.1) : sk j = sk' j := by
    have eq : pk j = initial (scene t.2.2.1) j := by
      rcases ne with e|e <;> simp [pk,Menu.publicKeys,e]
    exact (key_valid S m q R z w j).symm.trans (congrArg (S.K z).sk eq.symm)
  change _ → selectAt Y z k x ids pk sk = selectAt Y z k x ids pk sk'
  by_cases off : b = false
  · exact fun _ ↦ congrArg _ (funext fun j ↦ agree j (.inl off))
  have yes := Bool.eq_true_of_not_eq_false off
  rintro (on|on)
  · exact (ok.replace (S := S) (U := U) z k x ids pk sk sk' t.2.1
      (fun j e ↦ agree j (.inr e)) (on.trans yes)).symm
  exact ok.replace (S := S) (U := U) z k x ids pk sk' sk t.2.1
    (fun j e ↦ (agree j (.inr e)).symm) (on.trans yes)

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
