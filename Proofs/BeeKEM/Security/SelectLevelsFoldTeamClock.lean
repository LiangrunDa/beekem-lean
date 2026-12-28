module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamPeople

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

namespace Personal

open Online.Adaptive.Ordinal (index index_eq target_le issued_le)
open Branching (fits)
open Family.Disclosure.Reads.ByRequest.Share.Paid (constant)

def overdue (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  ∃ s, Query.compromise b s ∈ t.log ∧ Scan.later t.log s b (PrefixClock.cut t i b s) < k

theorem late_iff (run : Replay.RealLog q hh k t) :
    overdue k i t b ↔ (blocked (through m i) k t b).Nonempty := by
  constructor
  · rintro ⟨s,leak,bad⟩
    obtain ⟨u,mem⟩ := (through_iff run leak).mpr bad
    obtain ⟨ban,keep⟩ := mem_inter.mp mem
    exact ⟨u,mem_inter.mpr ⟨mem_bans.mpr ⟨s,leak,ban⟩,keep⟩⟩
  rintro ⟨u,h⟩
  obtain ⟨ban,keep⟩ := mem_inter.mp h
  obtain ⟨s,leak,used⟩ := mem_bans.mp ban
  exact ⟨s,leak,(through_iff run leak).mp ⟨u,mem_inter.mpr ⟨used,keep⟩⟩⟩

theorem negative (run : Replay.RealLog q hh k t) {a : Addr m q}
    (no : request hh k i t a false) : overdue k i t a.1 :=
  (late_iff run).mpr ⟨a.2.val,no⟩

theorem exists_negative (run : Replay.RealLog q hh k t) (bad : overdue k i t b) :
    ∃ u, request hh k i t (b,u) false := by
  obtain ⟨r,h⟩ := (late_iff run).mp bad
  exact ⟨⟨r,Nat.lt_succ_of_le (demand_le run (mem_inter.mp h).2)⟩,h⟩

theorem late_reasons (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) :
    overdue k i t b ↔ ∃ s, Query.compromise b s ∈ t.log ∧
      (PrefixClock.Early i t b s ∨ PrefixClock.Excess k i t b s) := by
  exact exists_congr fun _ ↦ and_congr_right fun leak ↦
    (through_iff run leak).symm.trans (through_reasons run hit pos leak)

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
