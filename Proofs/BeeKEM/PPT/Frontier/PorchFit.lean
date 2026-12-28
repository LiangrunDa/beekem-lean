module

public import Proofs.BeeKEM.PPT.Frontier.PorchValid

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
open Levels.Meter

theorem key_work (b : Boxes p) (u : Efficient S W Y) (v : Moving.Printed G)
    (client : FlexControl (channel S W m) W U)
    (safe : Safe Y G) (flag : Bool) {F : KeyInput → Bool × Word}
    (tf : ComputableInPolyTime F keyEncoding resultEncoding)
    (ok : GoodKey flag p u v U F) :
    KeyWork (keySource p (position p v)) (Wire.keyInput S W frame)
      (fun z k ↦ (actual S (projected S Y) G U z k).keyTest flag) := by
  obtain ⟨f,time,yes⟩ := (wide_work b u.width v client).1
  refine ⟨keyNext F f,keyNext_time tf time,?_⟩
  intro z k w y
  let t := (Intake.rawKey S.T bits m q H R z).get w
  let Z := actual S (projected S Y) G U z k
  have claim := ok z k t y
  dsimp only at claim
  change keyNext F f (((z,k),Wire.keyInput S W frame z y),(keySource p (position p v)).code z t)
    = (Z.keyTest flag t y).value
  cases hit : target (R z) (H z) t.1 with
  | none =>
    simp only [hit] at claim
    unfold Layers.width at hit
    simp only [keyNext,claim,Bool.false_eq_true,ite_false,Menu.keyTest,hit]
  | some a =>
    let d := Z.keyLabel flag a.index t y
    simp only [hit] at claim
    unfold Layers.width at hit
    have matchKey := aligned (U := U) (S := S) safe z k a.index flag w y
    let e := proposal Y z k a.index flag t y
    by_cases active : Z.assigned d a.index t.2.1 = flag
    · have eq : e = d := matchKey (.inr active)
      change F _ = (decide (Z.assigned e a.index t.2.1 = flag),
        (keySource p (wide_position p u.width v)).code z
          (((Z.send e a.index).val,t.1.2),(keySwap (Z.order e) t).2)) at claim
      rw [eq] at claim
      simp only [keyNext,claim,decide_eq_true_eq,Menu.keyTest,hit]
      dsimp only [d,Z] at active
      simp only [Z,d,active,ite_true]
      obtain ⟨j,perm⟩ := key_readdress S.T bits m q H R R₁ z (Z.order d) w
        (Z.send d a.index) (Menu.target_bound hit)
      have aligned := yes z k j y
      erw [perm] at aligned
      exact aligned
    · have off : Z.assigned e a.index t.2.1 ≠ flag := by
        intro he
        have eq : e = d := matchKey (.inl he)
        exact active (eq ▸ he)
      dsimp only [d] at active
      dsimp only [Z,e] at off
      simp only [keyNext,claim,decide_eq_true_eq,Menu.keyTest,hit,
        ite_eq_right active,ite_eq_right off]

theorem enc_work (b : Boxes p) (u : Efficient S W Y) (v : Moving.Printed G)
    (client : FlexControl (channel S W m) W U)
    {F : EncInput → Bool × Word}
    (tf : ComputableInPolyTime F encEncoding resultEncoding)
    (ok : GoodEnc p u v U F) :
    CipherWork (encSource p (position p v)) S W.ciphertext
      (fun z k ↦ (actual S (projected S Y) G U z k).encTest ()) := by
  obtain ⟨f,g,time,fast,yes,done⟩ := (wide_work b u.width v client).2
  let pad := fun z ↦ message S z (S.fill z)
  refine ⟨encPair F f pad,encNext F g,encPair_time tf time (pad_time p.size p.good),
    encNext_time tf fast,?_,?_⟩
  · intro z k w
    let t := (rawEnc S.T bits m q H R z).get w
    let Z := actual S (projected S Y) G U z k
    have claim := ok z k t (enc_valid S m q R z w)
    dsimp only at claim
    change encPair F f pad ((z,k),(encSource p (position p v)).code z t) =
      pairOf S z (Z.encTest () t)
    cases hit : target (R z) (H z) t.1 with
    | none =>
      simp only [hit] at claim
      unfold Layers.width at hit
      simp only [encPair,claim,Bool.false_eq_true,ite_false,Menu.encTest,hit]
      rfl
    | some a =>
      let d := Z.encLabel a.index t
      simp only [hit] at claim
      unfold Layers.width at hit
      simp only [encPair,claim,ite_true,Menu.encTest,hit]
      obtain ⟨j,perm⟩ := enc_readdress S.T bits m q H R R₁ z (Z.order d) w
        (Z.send d a.index) (Menu.target_bound hit)
      have aligned := yes z k j
      erw [perm] at aligned
      exact aligned
  · intro z k w y
    let t := (rawEnc S.T bits m q H R z).get w
    let Z := actual S (projected S Y) G U z k
    have claim := ok z k t (enc_valid S m q R z w)
    dsimp only at claim
    change encNext F g (((z,k),W.ct z y),(encSource p (position p v)).code z t) =
      bitOf (Z.encTest () t) y
    cases hit : target (R z) (H z) t.1 with
    | none =>
      simp only [hit] at claim
      unfold Layers.width at hit
      simp only [encNext,claim,Bool.false_eq_true,ite_false,Menu.encTest,hit]
      rfl
    | some a =>
      let d := Z.encLabel a.index t
      simp only [hit] at claim
      unfold Layers.width at hit
      simp only [encNext,claim,ite_true,Menu.encTest,hit]
      obtain ⟨j,perm⟩ := enc_readdress S.T bits m q H R R₁ z (Z.order d) w
        (Z.send d a.index) (Menu.target_bound hit)
      have aligned := done z k j y
      erw [perm] at aligned
      exact aligned

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
