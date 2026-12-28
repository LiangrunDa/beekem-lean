module

public import Proofs.BeeKEM.PPT.Frontier.IntakeFast
public import Proofs.BeeKEM.PPT.Frontier.IntakePrint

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

def pointer (q r L : Nat → Nat) (x : Nat × Word) : Bool × Nat :=
  let y := selectLayer (Layers.width (rowCount q (size L (Varying.height q)) r) q)
    (Varying.height q) (x.1,left x.2)
  (y.1,y.2.1)

theorem pointer_time (p : Inputs S W m q r) (v : Moving.Printed G) :
    ComputableInPolyTime (pointer q r L) (encProd encUnary encBits) (encProd encBool encNat) :=
  let y := (selectLayer_time (position p v) p.size.height).comp
    ((ComputableInPolyTime.fst encUnary encBits).prod
      (left_time (ComputableInPolyTime.snd encUnary encBits)))
  y.fst'.prod y.snd'.fst'

open Flex.Machine (target Target)

theorem pointer_some {z : Nat} {a : Flex.Machine.Address} {u : Target (R z) (H z)}
    (hit : target (R z) (H z) a = some u) (w : Word) :
    pointer q r L (z,frame (frame (encNat a.1,encNat a.2),w)) = (true,u.index.val) := by
  simp only [pointer,left,unpair_frame,selectLayer_some (Q := R) (h := H) (z := z) hit]

theorem pointer_none {z : Nat} {a : Flex.Machine.Address}
    (miss : target (R z) (H z) a = none) (w : Word) :
    pointer q r L (z,frame (frame (encNat a.1,encNat a.2),w)) = (false,0) := by
  simp only [pointer,left,unpair_frame,selectLayer_none (Q := R) (h := H) (z := z) miss]

def reads (m : Nat → Nat) (x : (Nat × Word) × Word) :=
  let i := ofBits (left (right x.1.2))
  if 0 < i then readBit x.2 (min (m x.1.1+1) (i-1)) else false

theorem reads_time (p : Inputs S W m q r) :
    ComputableInPolyTime (reads m) (encProd (encProd encUnary encBits) encBits) encBool := by
  have x := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
  have w := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
  have i := bitsToNat.comp (left_time (right_time x.snd'))
  have n := unary_add' (p.size.members.comp x.fst') (.const 1)
  have atIx := binary_min_unary' n (binary_sub' i (.const 1))
  exact (binary_lt' (.const 0) i).ite_decide (readBit_time.comp (w.prod atIx)) (.const false)

theorem reads_value {z : Nat} (k : Nat) (Z : Menu (P z) (bits z) (m z) (q z) (H z)
    (rows₀ z) (rows₁ z) (Fin (2 ^ s z))) (d : Fin (2 ^ s z)) (x : Fin (R z)) (w w' : Word) :
    reads m ((z,frame (w,frame (encNat k,w'))),List.ofFn (Z.pick d x)) = Z.assigned d x k := by
  have back : ofBits (encNat k) = k := Decoder.nat.decode_enc k
  simp only [reads,left,right,unpair_frame,back,readBit_initial,Menu.assigned]
  by_cases h : 0 < k
  · rw [ite_eq_left h]
    by_cases low : k - 1 < m z + 1
    · simp only [min_eq_right low.le,dite_eq_left low,dite_eq_left (show 1 ≤ k ∧ k-1 < m z + 1 from ⟨h,low⟩)]
    · simp [min_eq_left (le_of_not_gt low),low]
  · simp only [ite_eq_right h,dite_eq_right (show ¬(1 ≤ k ∧ k-1 < m z + 1) from fun a ↦ h a.1)]

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
