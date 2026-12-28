module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityOrigin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

open Roster (Aligned Event events)
variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)} {c : Nat}

def adds (t : Transcript (User m)) (c : Nat) : Nat :=
  ((t.dag.past c).filter fun j ↦
    ∃ u b : User m, (j,Event.add u b) ∈ events t.log).card

def leaves (n : Nat) := 2^Nat.clog 2 (n+2)

def capacity (t : Transcript (User m)) (c : Nat) : Nat :=
  min (min ((t.dag.past c).card+1) c) (leaves (adds t c) - 1)

theorem adds_eq (log : Aligned v t.dag t.log) (mem : c ∈ v.seen) :
    adds t c = addCountOn v.net (v.net.dag.past c) := by
  unfold adds addCountOn
  rw [← log.graph]
  congr 1
  apply filter_congr
  intro j seen
  have present := v.closed c mem seen
  simp only [log.records j (log.positive j present),present,true_and]
  rw [(v.honest j present).2]
  cases v.ops j <;> simp [Roster.erase,Action.send,Message.added]

theorem adds_le (t : Transcript (User m)) (c : Nat) : adds t c ≤ (t.dag.past c).card :=
  card_filter_le _ _

theorem past_lt (log : Aligned v t.dag t.log) (mem : c ∈ v.seen) :
    (t.dag.past c).card < c := by
  rw [← log.graph]
  have sub : insert 0 (v.net.dag.past c) ⊆ range c := by
    intro j hj
    rcases mem_insert.mp hj with rfl | old
    · exact mem_range.mpr (log.positive _ mem)
    exact mem_range.mpr (v.net.dag.ranked old)
  have no : 0 ∉ v.net.dag.past c :=
    fun h ↦ (lt_irrefl 0) (log.positive _ (v.closed _ mem h))
  have h := card_le_card sub
  rw [card_insert_of_notMem no,card_range] at h
  exact h

theorem leaves_bounds (n : Nat) : n+2 ≤ leaves n ∧ leaves n ≤ 2*(n+1) := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  unfold leaves
  cases eq : Nat.clog 2 (n+2) with
  | zero => simp; omega
  | succ k =>
    rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact Nat.le_of_lt_succ (Nat.pow_lt_of_lt_clog (by omega : k < Nat.clog 2 (n+2)))

theorem capacity_bounds (log : Aligned v t.dag t.log) (mem : c ∈ v.seen) :
    adds t c + 1 ≤ capacity t c ∧ capacity t c < leaves (adds t c) := by
  have one := adds_le t c
  have two := past_lt log mem
  have three := (leaves_bounds (adds t c)).1
  unfold capacity
  omega

theorem actual_capacity (log : Aligned v t.dag t.log) (mem : c ∈ v.seen) :
    2^(v.net.materialize (v.net.dag.past c)).depth ≤ leaves (adds t c) := by
  rw [adds_eq log mem]
  exact Nat.pow_le_pow_right (by decide) (depth_materialize ..)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
