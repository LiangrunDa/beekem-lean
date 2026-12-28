module

public import Proofs.BeeKEM.PPT.Frontier.AfterPlan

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

def OnAccept (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (C : Criteria m q r) : Prop :=
  ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) x y,
      let t := Groups.transcript (Varying.positive q z) (S.K z) (S.e z)
        (transform S m q z) k (flexPlayer T a.val z) x y
      Replay.RealLog (q z) (Varying.positive q z) k t → Screen.Accept k i.val t → C z k a i t

theorem OnAccept.mono (ok : OnAccept S T C)
    (step : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a i t, Replay.RealLog (q z) (Varying.positive q z) k t →
      Screen.Accept k i.val t → C z k a i t → D z k a i t) : OnAccept S T D := by
  filter_upwards [ok] with z hz
  exact fun k hp cap a i x y run hit ↦
    step z k hp cap a i _ run hit (hz k hp cap a i x y run hit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

noncomputable abbrev missed (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (C : Criteria m q r) : Residual.Amount :=
  cut q (loss S (transform S m q) (fun z a ↦ flexPlayer T a.val z) C)

theorem replace (p : Inputs S W m q r) (hk : HKR S W)
    (ok : OnAccept S T (fun z k a i t ↦ C z k a i t ↔ D z k a i t)) :
    Residual.Close (missed S T C) (missed S T D) := by
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  have small := (low.add low).mul_poly (pq.add (PolyBound.const 1))
  obtain ⟨n,ok⟩ := Filter.eventually_atTop.mp ok
  refine UniformSmall.iff_accuracy.mpr fun j ↦ ?_
  obtain ⟨l,le⟩ := small.accuracy j
  refine ⟨max n l,fun z hz k hp ↦ ?_⟩
  refine le_trans (mul_le_mul_right ?_ _) (le z (le_of_max_le_right hz) k hp)
  apply Records.mean_bound (Phase.Private.positive r z)
  intro a i
  let u := clipped q z k
  let A := flexPlayer T a.val z
  let K := S.K z
  let e := S.e z
  let F := transform S m q z
  apply Listing.rate_error (pos z) u i K e F A (S.S z)
    (fun _ t ↦ Screen.Accept u i.val t ∧ ¬ C z u a i t)
    (fun _ t ↦ Screen.Accept u i.val t ∧ ¬ D z u a i t)
  intro bit w inj
  obtain ⟨y,view,_⟩ := Screen.simulate (fun _ ↦ true) (generate _ _ _ (pos z) K e)
    F u (A (Derived.tags w.1)) w.1 (ReadTree.cut (FlexEnd.At.cut i bit) w.2)
  have same : Groups.outcome (pos z) K e F u A i bit w =
      Groups.transcript (pos z) K e F u A w.1 y := view
  rw [same]
  have real : Replay.RealLog (q z) (pos z) u (Groups.transcript (pos z) K e F u A w.1 y) :=
    .mk K e F w.1 y (fun _ ↦ false) (A (Derived.tags w.1))
      (Select.Meter.Actor.tagged_limit (fix T a.val) z _) (Nat.lt_succ_self _) inj
  apply and_congr_right
  intro hit
  exact not_congr (ok z (le_of_max_le_left hz) u (clipped_pos q z hp)
    (clipped_le q z k) a i w.1 y real hit)

end After

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
