module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkRead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

open Finset
open AncestorCheck (age linked clash Report Cause Token Missing)
open TracePlan (required stale recent extra)
open Timing (EntryLog)

variable {p : Rule (User m)} {t : Transcript (User m)} {s : View} {x : User m}
    {hh : 0 < h} {i j : Slot q} {e : Nat} {a : Token m q}

theorem earlier_update (miss : Missing i t x s (some j)) :
    j.val+1 ∈ t.dag.past (i.val+1) := by
  obtain ⟨e,_,seen,_,prior⟩ := miss
  have before := prior j rfl
  rcases mem_insert.mp seen with eq|late
  · exact eq ▸ before
  exact t.dag.trans late before

structure OldRead (hh : 0 < h) (p : Rule (User m)) (i : Slot q) (t : Transcript (User m))
    (x : User m) (j : Slot q) : Prop where
  issued : Query.update x (j.val+1) ∈ t.log
  read : p x (j.val+1) = false
  held : Query.compromise x (t.dag.atEvent (j.val+1)) ∈ t.log
  miss : Missing i t x (t.dag.atEvent (j.val+1)) (some j)
  unasked : ¬ Timing.Asked t.log (j.val+1)
  stale : Sum.inr j ∈ TracePlan.stale hh i t

theorem OldRead.before (old : OldRead hh p i t x j) :
    t.dag.atEvent (j.val+1) ⊆ t.dag.past (i.val+1) :=
  t.dag.event_subset (t.dag.past_closed _) (earlier_update old.miss)

theorem OldRead.lt (old : OldRead hh p i t x j) : j < i :=
  Nat.lt_of_succ_lt_succ (t.dag.ranked (earlier_update old.miss))

theorem OldRead.extra {k : Nat} (old : OldRead hh p i t x j)
    (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Sum.inr j ∈ TracePlan.extra hh i t :=
  mem_toRight.mp (run.stale_extra hit.2.2 (mem_toRight.mpr old.stale))

theorem Ledger.old_read {r : Fin 3} (ledger : Ledger p (Reserve.ids m) t)
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept 1 i.val t)
    (leak : Query.compromise x s ∈ t.log)
    (bad : clash (required hh i t) t 1 x s (some j))
    (why : Cause hh 1 i t x s (some j) r) :
    s = t.dag.atEvent (j.val+1) ∧ r = 1 ∧ OldRead hh p i t x j := by
  rcases why with ⟨_,no,_⟩ | ⟨stage,miss,_,_,tail⟩ | ⟨_,no,_⟩
  · contradiction
  · obtain ⟨rfl,read⟩ := ledger.just_read leak bad
    obtain ⟨⟨on,seen,rot⟩,young⟩ := bad
    have lt := t.dag.ranked (earlier_update miss)
    refine ⟨rfl,stage,rot,read,leak,miss,(tail j rfl).2,TracePlan.mem_stale.mpr
      ⟨?_,on,fun recent ↦ young.not_ge (TracePlan.enough_row log hit leak recent seen rot)⟩⟩
    intro eq
    cases Sum.inr.inj eq
    exact lt_irrefl _ lt
  contradiction

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
