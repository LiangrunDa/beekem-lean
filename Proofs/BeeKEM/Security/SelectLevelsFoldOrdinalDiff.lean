module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalErrors

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Ordinal

open Turns (atSlot)

variable {b : User m} {r : Transcript (User m)} {c : Nat}

open TracePlan (stale)

namespace Chart

variable (D : Chart m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))

def diff (b : User m) : Finset (Fin (q+2)) :=
  univ.filter fun u ↦ 0 < u.val ∧ D.mark b u ≠ decide (u = index q (atSlot t i b))

def delta := ∑ b, (D.diff i t b).card

def changed (b : User m) := (D.diff i t b).biUnion (slots t b)

def bound := (D.initialErrors hh k i t).card + (stale hh i t).toRight.card + D.delta i t

variable {hh k i t} (run : Replay.RealLog q hh k t)
include run

theorem changed_le (b : User m) : (D.changed i t b).card ≤ (D.diff i t b).card := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := D.diff i t b) (fun u _ ↦ slot_one run b u)

theorem changed_mem (b : User m) (rot : Query.update b (j.val+1) ∈ t.log)
    (bad : D.policy.rows t j ≠ decide (atSlot t j b = atSlot t i b))
    (hit : Screen.Accept k i.val t) : j ∈ D.changed i t b := by
  apply mem_biUnion.mpr
  refine ⟨_,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,mem_slots.mpr ⟨rot,rfl⟩⟩
  · rw [index_eq (issued_le run rot)]
    exact Turns.pos_at rot
  rw [← D.selected run rot]
  have iff : index q (atSlot t j b) = index q (atSlot t i b) ↔ atSlot t j b = atSlot t i b := by
    rw [Fin.ext_iff,index_eq (issued_le run rot),index_eq (target_le run hit b)]
  simpa only [iff] using bad

variable (hit : Screen.Accept k i.val t)
include hit

theorem rows_sub : (D.policy.errors hh k i t).toRight ⊆
    (stale hh i t).toRight ∪ univ.biUnion (D.changed i t) := by
  intro j error
  by_cases st : j ∈ (stale hh i t).toRight
  · exact mem_union_left _ st
  apply mem_union_right
  rw [mem_biUnion]
  rcases (D.errors_right hh k i t j).mp error with ⟨old,off⟩|⟨held,on⟩
  · obtain ⟨b,rot,eq⟩ := need_eq run hit old st
    exact ⟨b,mem_univ _,D.changed_mem run b rot (by simp [off,eq]) hit⟩
  obtain ⟨b,rot,ne⟩ := held_ne run hit held
  exact ⟨b,mem_univ _,D.changed_mem run b rot (by simp [on,ne]) hit⟩

theorem misses_le : D.policy.misses hh k i t ≤ D.bound hh k i t := by
  have sub := (card_le_card (D.rows_sub run hit)).trans (card_union_le ..)
  have ch : (univ.biUnion (D.changed i t)).card ≤ D.delta i t :=
    card_biUnion_le.trans (sum_le_sum fun b _ ↦ D.changed_le run b)
  rw [Policy.misses,← card_toLeft_add_card_toRight,D.errors_left,bound]
  omega

end Chart

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
