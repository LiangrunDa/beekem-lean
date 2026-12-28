module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

variable {V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive.Ordinal (issued_le)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}

open LeafChoice (exposed mem_exposed)
open Timing (counter)
open TracePlan (LocalPeers)

variable {s : View}

theorem tail_end {e : Nat} (late : roof (Scan.personalEvents t.log s b) ≤ e) :
    Scan.issuedAfter t.log s b e = 0 := by
  rw [Scan.issuedAfter,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨mem,gt⟩ := mem_filter.mp hu
  exact gt.not_ge ((below mem).trans late)

theorem ban_nonempty (run : Replay.RealLog q hh k t) (pos : 0 < k)
    (leak : Query.compromise b s ∈ t.log) : (bans k t b).Nonempty := by
  let e := roof (Scan.personalEvents t.log s b)
  rcases le_or_gt e (Scan.lastAdd t.log s b) with le|gt
  · have late := tail_end le
    rw [Scan.after_adds] at late
    exact ⟨0,mem_bans.mpr ⟨s,leak,Turns.zero_segment.mpr
      (Turns.initial_iff.mp (late.symm ▸ pos))⟩⟩
  have positive : 0 < e := Nat.zero_le _ |>.trans_lt gt
  obtain ⟨seen,add|rot⟩ := Scan.mem_personalEvents.mp (roof_mem positive)
  · exact (gt.not_ge (below (Scan.mem_added.mpr ⟨seen,add⟩))).elim
  have eq := slot_eq run positive rot
  have update : Query.update b ((Repeated.slot q e).val+1) ∈ t.log := by rwa [eq]
  refine ⟨_,mem_bans.mpr ⟨s,leak,(Turns.at_segment run.log leak update).mpr ?_⟩⟩
  rw [eq,tail_end (show roof (Scan.personalEvents t.log s b) ≤ e from le_rfl)]
  exact ⟨seen,pos⟩

theorem affected_eq (run : Replay.RealLog q hh k t) (pos : 0 < k) :
    affected q k t = exposed t := by
  refine Subset.antisymm (affected_subset ..) fun b mem ↦ ?_
  obtain ⟨s,leak⟩ := mem_exposed.mp mem
  rw [mem_affected,forbidden_eq run]
  exact ban_nonempty run pos leak

theorem price_exposed (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (vis : LocalPeers i t) : price hh k i t = (exposed t).card := by
  rw [price_local run hit vis,affected_eq run pos]

theorem local_iff (R : Nat) (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (vis : LocalPeers i t) :
    (∃ C : Word m q R, Covers ((chart q (denies C)).policy.atLog t) hh k i t) ↔
      TracePlan.InitialClear k i t ∧ (exposed t).card ≤ R := by
  rw [exact_price R run hit,price_exposed run hit pos vis,Online.Cuts.Full,
    run.local_full hit vis]

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
