module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionLimit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains extract)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {a b u : Coord m q}
    {c : Seed m q h} {M N : Profile m q} {k R W : Nat} {hh : 0 < h}
    {L J : Finset (Coord m q)}

open TracePlan (ceiling expiry Feasible Above Band)

variable (ref : Fin W → Seed m q h)

def radiusLimit (hh : 0 < h) (R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  univ.sup fun a ↦ limit hh R i t (ref a)

def stopAt (hh : 0 < h) (R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  if (Evidence.byLog q h 0 t).optimal.keep i = h then
    min (ceiling hh i t) (radiusLimit ref hh R i t)
  else 0

def threshold (hh : 0 < h) (R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  max (expiry (Profile.entire m q) t) (stopAt ref hh R i t)

theorem radius_iff (hh : 0 < h) (pos : 0 < k) :
    (k : WithTop Nat) ≤ radiusLimit ref hh R i t ↔ ∃ a, ¬ Over k R i t (ref a) := by
  simp only [radiusLimit,Finset.le_sup_iff (positive pos),mem_univ,true_and,limit_le hh pos]

theorem stop_iff (hh : 0 < h) (pos : 0 < k) :
    Near ref k R i t ↔ (k : WithTop Nat) ≤ stopAt ref hh R i t := by
  rw [near_iff hh,TracePlan.full_iff_le hh,stopAt]
  unfold Feasible
  split
  next yes =>
    rw [and_iff_right yes,le_min_iff,radius_iff ref hh pos]
  next no =>
    simp only [no,false_and]
    exact iff_of_false id (positive pos).not_ge

theorem above_iff (hh : 0 < h) (pos : 0 < k) :
    pending ref k R i t ↔ Above i k t (threshold ref hh R i t) := by
  rw [pending,Above,threshold,stop_iff ref hh pos,TracePlan.outside_iff,not_le,not_le,
    max_lt_iff,and_comm (a := stopAt ref hh R i t < (k : WithTop Nat))]

theorem interval_iff (hh : 0 < h) (log : Timing.EntryLog t.dag t.log) (pos : 0 < k) :
    pending ref k R i t ↔ Band i k t (threshold ref hh R i t) :=
  (above_iff ref hh pos).trans (TracePlan.band_iff log pos)

theorem limit_bound (hh : 0 < h) :
    threshold ref hh R i t ≤ ceiling hh i t := by
  apply max_le (TracePlan.entire_le ..)
  unfold stopAt
  split
  · exact min_le_left ..
  exact bot_le

theorem includes_expired (hh : 0 < h) (log : Timing.EntryLog t.dag t.log)
    (pos : 0 < k) (expired : TracePlan.expired hh k i t) :
    pending ref k R i t :=
  (interval_iff ref hh log pos).mpr
    ⟨expired.1,(limit_bound ref hh).trans_lt expired.2.1,expired.2.2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
