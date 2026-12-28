module

public import Proofs.BeeKEM.PPT.Frontier.AfterBudget
public import Proofs.BeeKEM.PPT.Frontier.AfterEdits
public import Proofs.BeeKEM.PPT.Frontier.AfterReads
public import Proofs.BeeKEM.PPT.Frontier.AfterSuffix
public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierTerms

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

open Family.Disclosure.Reads

variable {M Q h k : Nat} {i : Wide.Slot Q} {t : Transcript (User M)} {hh : 0 < h}

def Simple (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) (z e : Nat) :=
  remaining t ≤ e * Nat.log 2 z + 2 ∨ edits hh k i t ≤ e ∨
    k * further t ≤ e ∨ (Levels.Frontier.edits t).card ≤ 2

theorem from_log (hp : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t) {z e : Nat} (nz : 0 < z)
    (short : remaining t ≤ e * Nat.log 2 z + 2) :
    price hh k i t ≤ z^e := by
  refine (price_marked hp run hit ok).trans ?_
  have cap : remaining t - 2 ≤ Nat.log 2 z * e := by rw [Nat.mul_comm]; omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) cap).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ nz.ne') _

theorem from_edits (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t) {e : Nat} (few : edits hh k i t ≤ e) :
    price hh k i t ≤ (Q+1)^e :=
  (edits_bound run hit ok).trans (Nat.pow_le_pow_right (Nat.succ_pos _) few)

theorem from_further (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t) {e : Nat} (few : k * further t ≤ e) :
    price hh k i t ≤ (Q+1)^e :=
  from_edits run hit ok ((edits_le hh k i t).trans ((payment run hit).trans few))

theorem from_changes (hp : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t)
    (few : (Levels.Frontier.edits t).card ≤ 2) :
    price hh k i t ≤ (Q+1)^3 := by
  have clear : ¬TracePlan.Unseen i t :=
    fun dark ↦ Levels.Frontier.cold_denied run hit hp dark ok
  exact (not_more ..).trans ((Levels.Frontier.two_changes run hit hp few).mpr clear).2

theorem affordable (pq : PolyBound q) {e : Nat}
    (ok : OnAccept S T (fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t →
      Simple (Varying.positive q z) k i t z e)) :
    Affordable S T := by
  have pz : PolyBound (fun z ↦ z^e) := ⟨e,0,fun _ _ ↦ le_rfl⟩
  refine ⟨fun z ↦ z^e + (q z+1)^e + (q z+1)^3,
    (pz.add (FrontierBound.poly pq e)).add (FrontierBound.poly pq 3),?_⟩
  filter_upwards [ok,Filter.eventually_ge_atTop 1] with z hz large
  intro k hp cap a i x y t run hit good

  rcases hz k hp cap a i x y run hit good with short|few|few|few
  · exact (from_log hp run hit good large short).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · exact (from_edits run hit good few).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · exact (from_further run hit good few).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · exact (from_changes hp run hit good few).trans (Nat.le_add_left _ _)

end After

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
