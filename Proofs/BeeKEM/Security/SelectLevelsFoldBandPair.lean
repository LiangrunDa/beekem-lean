module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandThird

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

theorem warning_three (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (auth : Authored v.net v.ops v.seen) (bar : Barrier t.dag s (t.dag.atEvent (i.val+1)))
    (last : e ∈ t.dag.batch s) (flag : e ∈ warnings i t) : 3 ≤ (cohort i t s).card := by
  obtain ⟨_,he,u,row,_,_,a,ha,ae,add,rem,ch,_,no⟩ := warning_iff.mp flag
  have same := Bands.concurrent bar last ha ae no
  rw [← log.graph] at bar last same he ha no ch
  have sub := v.net.dag.event_subset v.closed mem
  have inc := bar.sub.trans sub
  obtain ⟨path,ds,up⟩ := (sent_iff log mem he).mp row
  exact three v.honest auth inc (Bands.closed bar (v.net.dag.event_closed _))
    (cohort_contains log mem inc) last up same ae no
    ⟨mt (joins_iff log (sub ha)).mp add,mt (leaves_iff log (sub ha)).mp rem⟩
    ((changed_iff log mem ha).mpr ch).structural

def PairBatches (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ s, Barrier t.dag s (t.dag.atEvent (i.val+1)) →
    ∀ c ∈ t.dag.batch s, c ∈ departures i t → (cohort i t s).card ≤ 2

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem three_members (bar : Barrier t.dag s (t.dag.atEvent (i.val+1)))
    (last : e ∈ t.dag.batch s) (flag : e ∈ warnings i t) : 3 ≤ (cohort i t s).card := by
  cases run with
  | mk K a f x y w B limit room inj =>
    let D := generate m q h hh K a
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K a f k x y w B i up
    exact warning_three (Roster.aligned_derived D k (x,y) w B f) mem
      (ProximityLog.derived D k (x,y) w B f) bar last flag

theorem local_one (size : LocalSize i t 1) : LocalPeers i t := by
  intro b
  rw [sees_member_alert]
  intro j alarm
  obtain ⟨s,bar,last⟩ := Bands.locate t.dag alarm.1
  have flag := warning_iff.mpr ⟨b,alarm⟩
  exact (Nat.not_succ_le_self 2) ((three_members run up bar last flag).trans
    (size s bar j last flag))

theorem pair_batches (few : PairBatches i t) : LocalPeers i t := by
  apply local_one run up
  intro s bar j last flag
  obtain ⟨c,hc,co⟩ := warning_witness flag
  exact few s bar c (Bands.companion bar last co) hc

theorem pair_chosen (few : PairBatches i t) : chosen (required hh i t) = roster i t :=
  run.local_roster up (pair_batches run up few)

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
