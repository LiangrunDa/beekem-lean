module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedAll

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

namespace Priority

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits)
open Wide.Select.Meter (first_steps first_value)
open AncestorCheck (probe probe_iff probe_steps probeFee probe_poly stage allowed)
variable {M : Profile m q} {R : Tables m} {N : Nat}

def row (R : Tables m) (g : DAG) (M : Profile m q) (i j : Slot q) : Tick Bool :=
  Cost.someOf R.leaks fun e ↦ probe R g M 1 i ((e,0),some j)

theorem row_iff :
    (row (records t.log) t.dag M i j).value = true ↔
      ∃ x s, Query.compromise x s ∈ t.log ∧ clash M t 1 x s (some j) ∧
        allowed (some j) (AncestorCheck.stage (records t.log) t.dag i x s).value = true := by
  simp only [row,Cost.someOf_true,Prod.exists]
  exact ⟨fun ⟨x,v,mem,yes⟩ ↦ ⟨x,v,Scan.mem_leaks.mp mem,AncestorCheck.probe_iff.mp yes⟩,
    fun ⟨x,v,mem,yes⟩ ↦ ⟨x,v,Scan.mem_leaks.mpr mem,AncestorCheck.probe_iff.mpr yes⟩⟩

theorem row_of_old (old : OldRead hh p i t x j) :
    (row (records t.log) t.dag (required hh i t) i j).value = true := by
  have seen := PrefixClock.sees_iff.mpr (show Turns.visible t (t.dag.atEvent (j.val+1)) from
    ⟨_,mem_insert_self ..,x,old.issued⟩)
  have no : (PrefixClock.complete (records t.log) t.dag i x
      (t.dag.atEvent (j.val+1))).value ≠ true := by
    intro yes
    obtain ⟨e,up,inView,missing,_⟩ := old.miss
    simp only [PrefixClock.complete,records,Cost.every_true,Prod.forall,
      Scan.mem_updates,decide_eq_true_eq] at yes
    exact missing (yes x e up rfl inView)
  refine row_iff.mpr ⟨x,_,old.held,
    ⟨⟨(TracePlan.mem_stale.mp old.stale).2.1,mem_insert_self ..,old.issued⟩,?_⟩,?_⟩
  · simp only [age,last_has_zero,Nat.zero_lt_one]
  simp [AncestorCheck.stage,seen,no,allowed]

theorem row_exact (ledger : Ledger p (Reserve.ids m) t) (log : EntryLog t.dag t.log)
    (hit : Screen.Accept 1 i.val t) :
    (row (records t.log) t.dag (required hh i t) i j).value = true ↔
      ∃ x, OldRead hh p i t x j := by
  refine ⟨fun yes ↦ ?_,fun ⟨_,old⟩ ↦ row_of_old old⟩
  obtain ⟨x,s,leak,bad,ok⟩ := row_iff.mp yes
  have why := AncestorCheck.cause log hit leak Nat.zero_lt_one bad ok
    (AncestorCheck.stage_step log hit leak)
  exact ⟨x,(ledger.old_read log.toActual hit leak bad why).2.2⟩

theorem row_steps (ok : Meter.Log.Fits R N) (g : DAG) (M : Profile m q) (i j : Slot q) :
    (row R g M i j).steps ≤ scanBound N (probeFee N) :=
  Cost.someOf_steps ok.leaks fun e mem ↦ probe_steps ok g M 1 i ((e,0),some j) mem

end Priority

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
