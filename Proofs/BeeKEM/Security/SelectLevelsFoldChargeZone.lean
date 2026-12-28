module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeTime

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Timing (counter)
open Turns (atSlot want bans needs)
open TracePlan (required)
open LeafChoice (exposed)

variable {hh : 0 < h} {k l r e : Nat} {i j : Slot q} {t : Transcript (User m)}
    {b c : User m} {s v : View}

noncomputable def latest (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (b : User m)
    (e : Nat) : Nat := by
  classical
  exact (univ.filter fun j ↦ needs hh i t b j ∧ j.val+1 ≤ e).sup fun j ↦ atSlot t j b

theorem at_most_latest (need : needs hh i t b j) (le : j.val+1 ≤ e) :
    atSlot t j b ≤ latest hh i t b e := by
  classical
  unfold latest
  exact le_sup (f := fun j ↦ atSlot t j b) (mem_filter.mpr ⟨mem_univ _,need,le⟩)

theorem latest_le (run : Replay.RealLog q hh k t) (leak : Query.compromise b s ∈ t.log)
    (seen : e ∈ s) :
    latest hh i t b e ≤ prev (want hh i t b) (counter t.log s b) := by
  classical
  obtain ⟨a,d,u,cut⟩ := (timeline run).locate leak
  unfold latest
  apply Finset.sup_le
  intro j hj
  obtain ⟨_,need,le⟩ := mem_filter.mp hj
  have old := (cut.seen_iff (Nat.succ_pos _) need.2).mpr (le.trans_lt (cut.inside _ seen))
  exact le_prev (Turns.mem_want.mpr (.inr ⟨j,need,rfl⟩))
    ((Turns.seen_iff run.log leak need.2).mp old)

def earlier (i : Slot q) (t : Transcript (User m)) := t.dag.past (i.val+1)

noncomputable def zone (hh : 0 < h) (i : Slot q) (t : Transcript (User m))
    (p : User m × Nat) :=
  (Scan.personalEvents t.log (earlier i t) p.1).filter fun e ↦ latest hh i t p.1 e = p.2

theorem zones_disjoint (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (U : Finset (User m × Nat)) : (U : Set (User m × Nat)).PairwiseDisjoint (zone hh i t) := by
  rintro ⟨b,l⟩ _ ⟨c,r⟩ _ ne
  refine disjoint_left.mpr fun e x y ↦ ?_
  obtain ⟨one,w⟩ := mem_filter.mp x
  obtain ⟨two,z⟩ := mem_filter.mp y
  have pos := run.log.toActual.past _ (Nat.succ_pos _) hit.2.2 e (Scan.mem_personalEvents.mp one).1
  have eq : b = c := unique_personal run pos one two
  subst c
  exact ne (Prod.ext rfl (w.symm.trans z))

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
