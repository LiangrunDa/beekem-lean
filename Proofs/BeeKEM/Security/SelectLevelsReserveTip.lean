module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Finset

variable {g : DAG} {qs : List (Query U)} {c e : Nat} {s : View} {x : U}

def tip (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) :=
  ((g.atEvent c).filter fun j ↦ (x,j) ∈ Scan.updates qs).sup id

theorem tip_eq :
    tip g qs c x = (Security.rotations qs (g.atEvent c) x).sup id := by
  unfold tip
  congr 1
  ext
  simp only [mem_filter,Scan.mem_updates,mem_rotations]

theorem le_tip (mem : e ∈ g.atEvent c) (up : Query.update x e ∈ qs) :
    e ≤ tip g qs c x := by
  rw [tip_eq]
  exact le_sup (f := id) (mem_rotations.mpr ⟨mem,up⟩)

theorem tip_mem (pos : 0 < tip g qs c x) :
    tip g qs c x ∈ g.atEvent c ∧ Query.update x (tip g qs c x) ∈ qs := by
  rw [tip_eq] at pos ⊢
  apply mem_rotations.mp
  have live : (Security.rotations qs (g.atEvent c) x).Nonempty := by
    by_contra no
    simp only [not_nonempty_iff_eq_empty.mp no,sup_empty,Nat.bot_eq_zero,lt_self_iff_false] at pos
  simpa using sup_mem_of_nonempty (f := id) live

theorem tip_le : tip g qs c x ≤ c := by
  rw [tip_eq]
  apply Finset.sup_le
  intro j h
  rcases mem_insert.mp (mem_rotations.mp h).1 with rfl|lt
  · exact le_rfl
  exact (g.ranked lt).le

theorem eq_tip (pos : 0 < e) (up : Query.update x e ∈ qs) :
    e = tip g qs c x ↔ Archive.LastRotation g qs c x e := by
  constructor
  · rintro rfl
    exact ⟨(tip_mem pos).1,fun _ h r ↦ le_tip h r⟩
  intro last
  have le := le_tip last.1 up
  exact le.antisymm (last.2 _ (tip_mem (pos.trans_le le)).1 (tip_mem (pos.trans_le le)).2)

theorem age (log : Timing.Actual g qs) (safe : BeePred g k qs)
    (asked : Timing.Asked qs c) (leak : Query.compromise x s ∈ qs)
    (seen : e ∈ s) (up : Query.update x e ∈ qs) (last : e = tip g qs c x) :
    k ≤ Scan.issuedAfter qs s x e := by
  have prior := (eq_tip (log.positive _ _ leak _ seen) up).mp last
  apply le_trans _ Scan.later_le
  rw [Scan.later_eq]
  exact (Timing.Witness.of_latest asked seen up prior).row_count log safe leak seen up prior.1

theorem away (log : Timing.Actual g qs) (safe : BeePred g k qs)
    (asked : Timing.Asked qs c) (leak : Query.compromise x s ∈ qs)
    (seen : e ∈ s) (up : Query.update x e ∈ qs) (kept : Scan.issuedAfter qs s x e < k) :
    e ≠ tip g qs c x := fun last ↦ kept.not_ge (age log safe asked leak seen up last)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
