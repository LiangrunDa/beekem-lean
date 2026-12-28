module

public import Proofs.BeeKEM.PPT.Frontier.IntakeOn
public import Proofs.BeeKEM.PPT.Frontier.IntakeSeedMove
public import Proofs.BeeKEM.PPT.Frontier.IntakeActual
public import Proofs.BeeKEM.PPT.Frontier.IntakeSmall
public import Proofs.BeeKEM.PPT.Frontier.IntakeEarned
public import Proofs.BeeKEM.PPT.Frontier.IntakeCovered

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

open Levels.Family (cut)

theorem shares (sound : Moving.Sound G) :
    Shares s S (family Y G S U) (rawKey S.T bits m q H R)
      (fun z k ↦ (actual S Y G U z k).keyTest) := by
  intro z k hp hi
  let Z := actual S Y G U z k
  choose e ok using fun d ↦ key_perm S.T bits m q H R z (Z.order d)
  refine merges_of (fun d ↦ keySwap (Z.order d)) e ok ?_
  intro t w
  exact Z.key_merge (actual_correct sound z k hp hi) t w

theorem seals (sound : Moving.Sound G) :
    Seals s S (family Y G S U) (rawEnc S.T bits m q H R)
      (fun z k ↦ (actual S Y G U z k).encTest) := by
  intro z k hp hi
  let Z := actual S Y G U z k
  choose e ok using fun d ↦ enc_perm S.T bits m q H R z (Z.order d)
  refine merges_of (fun d ↦ encSwap (Z.order d)) e ok ?_
  intro t w
  exact Z.enc_merge (actual_correct sound z k hp hi) t w

def Built (S : Setup P bits) (W : Wire P) (Y : Signal P m q r s)
    (G : Moving.Plans m q L (Extra.width r s))
    (U : Nat → Phase.Private.Tagged P bits m q σ r) : Prop :=
  (∀ b, KeyBody (Wire.keyInput S W frame)
    (RandomBits.programs (rawKey S.T bits m q H R) fun z k ↦ (actual S Y G U z k).keyTest b)) ∧
  CipherBody S W.ciphertext
    (RandomBits.programs (rawEnc S.T bits m q H R) fun z k ↦ (actual S Y G U z k).encTest ())

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem full_close (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (pl : PolyBound L) (build : Built S W Y (Moving.auto G) U) :
    Residual.Close (fun z k ↦ Phase.Private.totalFlex pos S (U (RandomBits.clipped q z k)) z k)
      (cut q (missed S Y G U)) := by
  have ok := Moving.auto_sound G
  refine close p hk (earned_small p pl ok ?_)
  exact all_small p hk se (Varying.poly_height (bounded p.size.queries))
    (shares ok) (seals ok) build.1 (fun _ ↦ build.2)

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
