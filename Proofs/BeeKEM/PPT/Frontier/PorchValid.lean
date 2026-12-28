module

public import Proofs.BeeKEM.PPT.Frontier.PorchAlign
public import Proofs.BeeKEM.PPT.Frontier.PorchSend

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

open Flex.Machine (Target target)

def GoodKey (b : Bool) (p : Inputs S W m q r) (u : Efficient S W Y) (v : Moving.Printed G)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (F : KeyInput → Bool × Word) : Prop :=
  ∀ z k (t : KeyTape (P z) (bits z) (m z) (q z) (H z)) (y : OneKey.Meter.Input (P z)),
    let Z := actual S (projected S Y) G U z k
    let x := F (((z,k),Wire.keyInput S W frame z y),(keySource p (position p v)).code z t)
    match target (R z) (H z) t.1 with
    | none => x.1 = false
    | some a =>
      let d := proposal Y z k a.index b t y
      x = (decide (Z.assigned d a.index t.2.1 = b),
        (keySource p (wide_position p u.width v)).code z
          (((Z.send d a.index).val,t.1.2),(keySwap (Z.order d) t).2))

def GoodEnc (p : Inputs S W m q r) (u : Efficient S W Y) (v : Moving.Printed G)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (F : EncInput → Bool × Word) : Prop :=
  ∀ z k (t : EncTape (P z) (bits z) (m z) (q z) (H z)),
    (∀ j, (S.K z).sk (initial (scene t.2.2.1.1) j) =
      ((scene t.2.2.1.1).1 (Wide.init j)).2) →
    let Z := actual S (projected S Y) G U z k
    let x := F ((z,k),(encSource p (position p v)).code z t)
    match target (R z) (H z) t.1 with
    | none => x.1 = false
    | some a =>
      let d := Z.encLabel a.index t
      x = (true,(p.encrypted (wide_position p u.width v) p.tagged).code z
        (((Z.send d a.index).val,t.1.2),(encSwap (Z.order d) t).2))

theorem prepKey_good (p : Inputs S W m q r) (u : Efficient S W Y) (v : Moving.Printed G) (b : Bool) :
    GoodKey b p u v U (prepKey u v b) := by
  intro z k t y
  dsimp only
  cases hit : target (R z) (H z) t.1 with
  | none =>
    have seen : pointer q r L (z,(keySource p (position p v)).code z t) = (false,0) :=
      pointer_none (q := q) (r := r) (L := L) (z := z) hit _
    simp only [prepKey,seen,Bool.false_and]
  | some a =>
    let Z := actual S (projected S Y) G U z k
    let d := proposal Y z k a.index b t y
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
    rw [slotAt_value (S := S) (Y := projected S Y) (G := G) (U := U) z k a.index,
      openKey_value p (position p v) b z _ t y,keysKey_value p (position p v) z t,
      choose_value (L := L) u,
      pickAt_value (S := S) (Y := projected S Y) (U := U) v,shift_value q N r s z]
    exact Prod.ext (congrArg (fun x ↦ decide (x = b)) flag)
      (packKey_value p (position p v) (wide_position p u.width v) z (Z.order d) t _ mask
        (Z.send d a.index).val)

theorem prepEnc_good (p : Inputs S W m q r) (u : Efficient S W Y) (v : Moving.Printed G) :
    GoodEnc p u v U (prepEnc u v) := by
  intro z k t valid
  dsimp only
  have real : (fun j : User (m z) ↦ ((scene t.2.2.1.1).1 (Wide.init j)).2) =
      (fun j ↦ (S.K z).sk (initial (scene t.2.2.1.1) j)) :=
    funext fun j ↦ (valid j).symm
  cases hit : target (R z) (H z) t.1 with
  | none =>
    have seen : pointer q r L (z,(encSource p (position p v)).code z t) = (false,0) :=
      pointer_none (q := q) (r := r) (L := L) (z := z) hit _
    simp only [prepEnc,seen]
  | some a =>
    let Z := actual S (projected S Y) G U z k
    let d := Z.encLabel a.index t
    have seen : pointer q r L (z,(encSource p (position p v)).code z t) = (true,a.index.val) :=
      pointer_some (q := q) (r := r) (L := L) (z := z) hit _
    have mask : ∀ j, readBit (List.ofFn (Z.pick d a.index)) j.val = Z.order d t.1 j := by
      intro j
      unfold Layers.width at hit
      simp only [readBit_initial,Menu.order,hit]
    simp only [prepEnc,seen]
    rw [slotAt_value (S := S) (Y := projected S Y) (G := G) (U := U) z k a.index,
      openEnc_value p (position p v) z _ t,keysEnc_value p (position p v) z t,
      choose_value (L := L) u,
      pickAt_value (S := S) (Y := projected S Y) (U := U) v,shift_value q N r s z]
    rw [real]
    exact Prod.ext rfl (packEnc_value p (position p v) (wide_position p u.width v) z
      (Z.order d) t _ mask (Z.send d a.index).val)

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
