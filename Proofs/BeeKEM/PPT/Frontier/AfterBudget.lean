module

public import Proofs.BeeKEM.PPT.Frontier.AfterCompare
public import Proofs.BeeKEM.PPT.Frontier.FairCut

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

namespace After

open Levels
open Porch (breadth Visited codeMask)

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Notice (transform)
open Levels.Family (cut)
open RandomBits (clipped clipped_le clipped_pos)
open Phase.Private (flexPlayer totalFlex)
open Lottery.Retry (mean)

open Records (Criteria loss)
open Records.Digits (full)
open scoped ENNReal

variable {C D : Criteria m q r}

def Affordable (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) : Prop :=
  ∃ d : Nat → Nat, PolyBound d ∧ OnAccept S T (fun z k _ i t ↦
    Cuts.Full (Varying.positive q z) k i t → price (Varying.positive q z) k i t ≤ d z)

theorem Affordable.budget (ok : Affordable S T) :
    ∃ e : Nat, OnAccept S T (fun z k a i t ↦
      priced m q r (FairRows.trialsBase e) z k a i t ↔ full m q r z k a i t) := by
  obtain ⟨d,⟨e,l,bound⟩,good⟩ := ok
  refine ⟨e,?_⟩
  filter_upwards [good, Filter.eventually_ge_atTop l] with z hz ge
  intro k hp cap a i x y t run hit
  refine ⟨fun h ↦ h.1,fun h ↦ ⟨h,?_⟩⟩
  exact (hz k hp cap a i x y run hit h).trans ((bound z ge).trans
    (Nat.pow_le_pow_left (Nat.le_succ _) e))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem OnAccept.small (p : Inputs S W m q r) (hk : HKR S W) (ok : OnAccept S T C) :
    UniformSmall (Residual.magnitude (missed S T C)) := by
  let all : Criteria m q r := fun _ _ _ _ _ ↦ True
  have yes : Records.Covered S (transform S m q) (fun z a ↦ flexPlayer T a.val z) all :=
    fun _ _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ _ _ ↦ trivial
  have same : OnAccept S T (fun z k a i t ↦ C z k a i t ↔ all z k a i t) :=
    ok.mono fun _ _ _ _ _ _ _ _ _ done ↦ iff_true_intro done
  exact (replace p hk same).transfer (PPT.uniform_of_zero yes.zero)

theorem full_close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (ok : Affordable S T) :
    Residual.Close (totalFlex pos S T) (missed S T (full m q r)) := by
  obtain ⟨e,valid⟩ := ok.budget
  exact Records.combine (priced_close b hk se client (FairRows.base_pos e)
    (FairRows.base_time e)) (replace p hk valid)

end After

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
