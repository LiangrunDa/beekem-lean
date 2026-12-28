module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandPair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Subview

variable {i j l : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k : Nat}
    {a : Coord m q} {x b : User m} {c e d r w n : Nat}

open Proximity Proximity.Bands

variable {v : BeeKEM.Sample (User m) P} {s z : View} {e f a' : Nat}

open Online

structure Limits (i : Slot q) (t : Transcript (User m)) (w n : Nat) : Prop where
  target : (members i t).card ≤ w+1
  localSize : LocalSize i t w
  count : (relevant i t).card ≤ n

def bandDepth (w n : Nat) := if w ≤ 1 then 0 else n * (w+2)

def bandQuota (w n : Nat) := allowance w w (bandDepth w n)

theorem quota_zero (w : Nat) : bandQuota w 0 = w := by
  simp [bandQuota,bandDepth,allowance]

theorem quota_pair (n : Nat) : bandQuota 1 n = 1 := by
  simp [bandQuota,bandDepth,allowance]

theorem of_local (peers : LocalPeers i t) (size : (members i t).card ≤ w+1) :
    Limits i t w n := by
  refine ⟨size,?_,by rw [relevant_empty.mpr peers,card_empty]; exact Nat.zero_le _⟩
  intro s bar j hj flag
  obtain ⟨b,alarm⟩ := warning_iff.mp flag
  exact ((sees_member_alert.mp (peers b) _) alarm).elim

theorem no_stages (peers : LocalPeers i t) : stages i t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨j,hj,_⟩ := stage_iff.mp hc
  obtain ⟨b,alarm⟩ := warning_iff.mp hj
  exact (sees_member_alert.mp (peers b) _) alarm

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem limits_people (size : (people i t).card ≤ w+1) (num : (departures i t).card ≤ n) :
    Limits i t w n := by
  refine ⟨(card_le_card (run.members_people up)).trans size,?_,(card_le_card relevant_sub).trans num⟩
  intro s bar _ _ _
  refine le_trans ?_ size
  apply card_le_card
  cases run with
  | mk K a f x y w B limit room inj =>
    let D := generate m q h hh K a
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K a f k x y w B i up
    exact cohort_people (Roster.aligned_derived D k (x,y) w B f) mem bar.sub

theorem limits_pair (few : PairBatches i t) (size : (members i t).card ≤ w+1) :
    Limits i t w n :=
  of_local (pair_batches run up few) size

theorem Limits.height (bound : Limits i t w n) : (stages i t).card ≤ bandDepth w n := by
  rw [bandDepth]
  split
  · rename_i one
    have small : LocalSize i t 1 := fun s bar j late flag ↦
      (bound.localSize s bar j late flag).trans (Nat.succ_le_succ one)
    rw [no_stages (local_one run up small),card_empty]
  exact (stage_count run up bound.localSize).trans (Nat.mul_le_mul_right _ bound.count)

theorem scope_bands (bound : Limits i t w n) : (scope i t).card ≤ bandQuota w n :=
  scope_stages run up (local_rows run up bound.target bound.localSize) (bound.height run up)

theorem estimate_bands (bound : Limits i t w n) : estimate k i t ≤ (q+1)^bandQuota w n :=
  estimate_scope (scope_bands run up bound)

omit up in
theorem bands_light (hit : Screen.Accept k i.val t) (bound : Limits i t w n) :
    Cuts.Full hh k i t ∧ Cuts.price hh k i t ≤ (q+1)^bandQuota w n ↔
      InitialClear k i t ∧ Disjoint (check k i t) (extra hh i t) :=
  light_of_estimate run hit (estimate_bands run hit.2.2 bound)

omit up in
theorem pair_light (hit : Screen.Accept k i.val t) (few : PairBatches i t)
    (size : (members i t).card ≤ w+1) :
    Cuts.Full hh k i t ∧ Cuts.price hh k i t ≤ (q+1)^w ↔ InitialClear k i t :=
  Cuts.local_light run hit (pair_batches run hit.2.2 few) size

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
