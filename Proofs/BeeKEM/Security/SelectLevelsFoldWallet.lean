module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPending

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Public (boundary)

variable {s : GroupAt m P} {g : Public.Group (User m) P} {qs : List (Query (User m))}
    {z : Roster.Event (User m)} {u : User m} {d k a : Nat}

open Scan

def view (s : GroupAt m P) (u : User m) := s.elim ∅ fun g ↦ g.inbox u

theorem Story.issued_after (log : Story qs (some g)) (u : User m) (r : Nat) :
    ((g.net.issued (g.inbox u) u).filter (r+1 < ·)).card =
      issuedAfter qs (g.inbox u) u r := by
  have issued (i : Nat) : i+1 ∈ g.net.issued (g.inbox u) u ↔
      i ∈ personalEvents qs (g.inbox u) u := by
    rw [issued_succ_iff,mem_personalEvents]
    refine and_congr_right fun hi ↦ ?_
    have line := log _ rfl i (g.sub u hi) u
    rw [line.1,line.2]
  have sets : (g.net.issued (g.inbox u) u).filter (r+1 < ·) =
      ((personalEvents qs (g.inbox u) u).filter (r < ·)).image Nat.succ := by
    ext j
    cases j with
    | zero => simp
    | succ i =>
      simp only [Finset.mem_filter,issued,Finset.mem_image,Nat.succ.injEq,exists_eq_right,
        Nat.succ_lt_succ_iff]
  rw [sets,Finset.card_image_of_injective _ Nat.succ_injective,issuedAfter]

theorem Story.kept (log : Story qs (some g))
    (mem : d ∈ (Retention.last k).keep (g.net.issued (g.inbox u) u))
    {r : Nat} (le : d ≤ r+1) : issuedAfter qs (g.inbox u) u r < k := by
  rw [← log.issued_after]
  refine lt_of_le_of_lt (Finset.card_le_card ?_) ((mem_newest (issued_of_kept mem)).mp mem)
  intro j hj
  obtain ⟨issued,lt⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨issued,le.trans_lt lt⟩

theorem Story.initial (log : Story qs (some g)) (safe : F.OutsideWallet qs k)
    (leak : Query.compromise u (g.inbox u) ∈ qs)
    (mem : d ∈ (Retention.last k).keep (g.net.issued (g.inbox u) u))
    (le : d ≤ lastAdd qs (g.inbox u) u + 1) : F.initial u = false := by
  apply Bool.eq_false_iff.mpr
  intro key
  have small := log.kept mem le
  rw [after_adds] at small
  exact small.not_ge ((safe _ _ leak).1 key)

theorem Story.row (log : Story qs (some g)) (safe : F.OutsideWallet qs k)
    (leak : Query.compromise u (g.inbox u) ∈ qs)
    (mem : d+1 ∈ (Retention.last k).keep (g.net.issued (g.inbox u) u))
    (pos : 0 < d) (le : d ≤ q+1) (rot : (g.net.msg d).Rotates u) :
    F.row (Repeated.slot q d) = false := by
  have seen := (issued_succ_iff.mp (issued_of_kept mem)).1
  have up := (log _ rfl _ (g.sub u seen) u).2.mpr rot
  apply Bool.eq_false_iff.mpr
  intro key
  have high := (safe _ _ leak).2 _ key
  rw [Plain.slot_eq ⟨pos,le⟩ (rfl : Repeated.slot q d = Repeated.slot q d) |>.symm] at high
  exact (log.kept mem le_rfl).not_ge (high seen up)

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
