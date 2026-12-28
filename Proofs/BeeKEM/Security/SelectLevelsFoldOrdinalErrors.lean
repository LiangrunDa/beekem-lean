module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalTarget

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

def slots (t : Transcript (User m)) (b : User m) (u : Fin (q+2)) : Finset (Slot q) :=
  univ.filter fun j ↦ (b,j.val+1) ∈ Scan.updates t.log ∧ index q (atSlot t j b) = u

theorem mem_slots {u : Fin (q+2)} :
    j ∈ slots t b u ↔ Query.update b (j.val+1) ∈ t.log ∧ index q (atSlot t j b) = u := by
  simp only [slots,mem_filter,mem_univ,true_and,Scan.mem_updates]

theorem issued_le (run : Replay.RealLog q hh k t) (rot : Query.update b (j.val+1) ∈ t.log) :
    atSlot t j b ≤ q+1 := by
  rw [← actual run (show IsUpdate t.log (j.val+1) from ⟨b,rot⟩)]
  exact bounded t j b

theorem slot_one (run : Replay.RealLog q hh k t) (b : User m) (u : Fin (q+2)) :
    (slots t b u).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj l hl
  obtain ⟨x,ex⟩ := mem_slots.mp hj
  obtain ⟨y,ey⟩ := mem_slots.mp hl
  apply same_slot run x y
  have eq := congrArg Fin.val (ex.trans ey.symm)
  rwa [index_eq (issued_le run x),index_eq (issued_le run y)] at eq

namespace Chart

variable (D : Chart m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))

def initialErrors :=
  ((Cuts.initial hh i t).filter fun x ↦ D.initial x = false) ∪
  ((LeafChoice.blocked k t).filter fun x ↦ D.initial x = true)

theorem errors_left : (D.policy.errors hh k i t).toLeft = D.initialErrors hh k i t := by
  ext x
  simp only [mem_toLeft,Policy.errors_iff,need,avoid,inl_mem_disjSum,initialErrors,
    mem_union,mem_filter]
  rfl

theorem errors_right (j : Slot q) :
    j ∈ (D.policy.errors hh k i t).toRight ↔
      (j ∈ Cuts.old hh i t ∧ D.policy.rows t j = false) ∨
      (j ∈ Cuts.held k i t ∧ D.policy.rows t j = true) := by
  simp only [mem_toRight,Policy.errors_iff,need,avoid,inr_mem_disjSum]
  rfl

end Chart

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
