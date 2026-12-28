module

public import Proofs.BeeKEM.PPT.Frontier.PorchTime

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

open Notice (transform)
open Levels.Family (cut)
open RandomBits (clipped clipped_le clipped_pos)
open Phase.Private (flexPlayer totalFlex)
open Lottery.Retry (mean)

def Describes (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (Y : Survey P m q r s) (G : Moving.Plans m q L (Extra.width r s))
    (C : Records.Criteria m q r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) x y,
    let t := Groups.transcript (pos z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer T a.val z) x y
    admits (projected S Y) G z k a i (Derived.tags x) (initial x) t ↔ C z k a i t

variable {C : Records.Criteria m q r}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem Describes.rate (ok : Describes S T Y G C) (z k : Nat) (hp : 1 ≤ k) (hi : k ≤ q z+2) :
    Intake.missed S (projected S Y) G (fun _ ↦ T) z k =
      Records.loss S (transform S m q) (fun z a ↦ flexPlayer T a.val z) C z k := by
  apply congrArg mean
  funext a
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg diff
  funext b
  rw [Adaptive.axisRate, Groups.publicMiss]
  congr 1
  ext w
  let A := flexPlayer T a.val z
  let F := transform S m q z
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true)
    (generate (m z) (q z) (H z) (pos z) (S.K z) (S.e z)) F k (A (Derived.tags w.1)) w.1
    (ReadTree.cut (FlexEnd.At.cut i b) w.2)
  have view : Groups.outcome (pos z) (S.K z) (S.e z) F k A i b w =
      Groups.transcript (pos z) (S.K z) (S.e z) F k A w.1 y := eq
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  apply not_congr
  change admits _ _ _ _ _ _ _ _ (Groups.outcome _ _ _ F k A i b w) ↔
    C _ _ _ _ (Groups.outcome _ _ _ F k A i b w)
  rw [view]
  exact ok z k hp hi a i _ _

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (u : Efficient S W Y) (v : Moving.Printed G)
    (safe : Safe Y G) (ok : Describes S T Y G C) :
    Residual.Close (totalFlex pos S T) (cut q (Records.loss S (transform S m q)
      (fun z a ↦ flexPlayer T a.val z) C)) := by
  let w := Notice.wider p ((Notice.defaultFast p u.width).prints p)
  have base := Intake.full_close p hk se (bounded v.count)
    (built b u (Moving.auto_print w v) safe.auto client.control)
  refine base.mono fun z k hp ↦ ?_
  simp only [Residual.magnitude,cut,ok.rate z _ (clipped_pos q z hp) (clipped_le q z k),le_refl]

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
