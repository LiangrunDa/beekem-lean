module

public import Proofs.BeeKEM.PPT.Frontier.PorchBase
public import Proofs.BeeKEM.PPT.Frontier.PorchOne
public import Proofs.BeeKEM.PPT.Frontier.PorchWalk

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

theorem walk_congr {P : Suite} {m n : Nat} (pk : User m → P.PK)
    (sk sk' : User m → P.SK) (a : Strategy (User m) (Phase.Answer (User m) P n)) (j : User m)
    (same : ∀ v, v ≠ j → sk v = sk' v) (notUsed : walk pk sk a j = true) :
    walk pk sk' a = walk pk sk a := by
  induction a with
  | stop _ => rfl
  | ask req f ih =>
    cases req with
    | compromise x =>
      rw [walk] at notUsed
      obtain ⟨ne,prior⟩ := Bool.and_eq_true_iff.mp notUsed
      have he := same x (Ne.symm (of_decide_eq_true ne))
      have heq : blank (n := n) pk sk' x = blank pk sk x := by simp only [blank,he]
      simp only [walk,heq,ih _ prior]
    | _ => rfl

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

def opening (T : Phase.Private.Tagged P bits m q σ r) : Survey P m q r (breadth m) :=
  fun z _ a _ ids pk sk ↦ codeMask (walk pk sk
    (Phase.Private.flexPlayer T a.val z ids (.inl (.ready pk))))

theorem opening_safe (T : Phase.Private.Tagged P bits m q σ r) :
    Safe (opening T) (single m q r) := by
  intro z k a i ids pk sk sk' u j other
  simp only [opening,single_mask]
  intro on
  exact congrArg codeMask (walk_congr _ _ _ _ u other on)

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
