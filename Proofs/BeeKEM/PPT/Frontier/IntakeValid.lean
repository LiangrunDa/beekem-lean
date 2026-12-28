module

public import Proofs.BeeKEM.PPT.Frontier.IntakeSend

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

namespace Intake

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P m q r s}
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

open Flex.Machine (target Target)

theorem prepKey_good (p : Inputs S W m q r) (u : Fast W Y) (v : Moving.Printed G) (b : Bool) :
    GoodKey b p u v U (prepKey u v b) := by
  intro z k t y
  dsimp only
  cases hit : target (R z) (H z) t.1 with
  | none =>
    have seen : pointer q r L (z,(keySource p (position p v)).code z t) = (false,0) :=
      pointer_none (q := q) (r := r) (L := L) (z := z) hit _
    simp only [prepKey,seen,Bool.false_and]
  | some a =>
    let Z := actual S Y G U z k
    let d := Z.keyLabel b a.index t y
    have seen : pointer q r L (z,(keySource p (position p v)).code z t) = (true,a.index.val) :=
      pointer_some (q := q) (r := r) (L := L) (z := z) hit _
    have mask : ∀ j, readBit (List.ofFn (Z.pick d a.index)) j.val = Z.order d t.1 j := by
      intro j
      unfold Layers.width at hit
      simp only [readBit_initial,Menu.order,hit]
    have flag : reads m ((z,(keySource p (position p v)).code z t),
        List.ofFn (Z.pick d a.index)) = Z.assigned d a.index t.2.1 :=
      reads_value (z := z) (m := m) (q := q) (r := r) (L := L) (s := s) (P := P)
        (bits := bits) t.2.1 Z d a.index _ _
    simp only [prepKey,seen,Bool.true_and]
    rw [slotAt_value (S := S) (Y := Y) (G := G) (U := U) z k a.index,
      openKey_value p (position p v) b z _ t y,chooseAt_value (S := S) (G := G) (U := U) u,
      pickAt_value (S := S) (Y := Y) (U := U) v,shift_value q N r s z]
    exact Prod.ext (congrArg (fun x ↦ decide (x = b)) flag)
      (packKey_value p (position p v) (wide_position p u.width v) z (Z.order d) t _ mask
        (Z.send d a.index).val)

theorem prepEnc_good (p : Inputs S W m q r) (u : Fast W Y) (v : Moving.Printed G) :
    GoodEnc p u v U (prepEnc u v) := by
  intro z k t
  dsimp only
  cases hit : target (R z) (H z) t.1 with
  | none =>
    have seen : pointer q r L (z,(encSource p (position p v)).code z t) = (false,0) :=
      pointer_none (q := q) (r := r) (L := L) (z := z) hit _
    simp only [prepEnc,seen]
  | some a =>
    let Z := actual S Y G U z k
    let d := Z.encLabel a.index t
    have seen : pointer q r L (z,(encSource p (position p v)).code z t) = (true,a.index.val) :=
      pointer_some (q := q) (r := r) (L := L) (z := z) hit _
    have mask : ∀ j, readBit (List.ofFn (Z.pick d a.index)) j.val = Z.order d t.1 j := by
      intro j
      unfold Layers.width at hit
      simp only [readBit_initial,Menu.order,hit]
    simp only [prepEnc,seen]
    rw [slotAt_value (S := S) (Y := Y) (G := G) (U := U) z k a.index,
      openEnc_value p (position p v) z _ t,chooseAt_value (S := S) (G := G) (U := U) u,
      pickAt_value (S := S) (Y := Y) (U := U) v,shift_value q N r s z]
    exact Prod.ext rfl (packEnc_value p (position p v) (wide_position p u.width v) z
      (Z.order d) t _ mask (Z.send d a.index).val)

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
