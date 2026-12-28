module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortSeen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem return_budget (pos : 0 < j) (up : Query.update b j ∈ t.log) (ne : i.val+1 ≠ j)
    (lt : j < l) (add : Query.add a b l ∈ t.log) :
    5 + t.log.countP readOnly ≤ q := by
  obtain ⟨_,w,log,auth,limit⟩ := sample run hit.2.2
  obtain ⟨hj,τ,sent⟩ := update_of_log log pos up
  have hl := ((log.records _ (pos.trans lt) _).mp (Roster.add_log.mpr add)).1
  have cost := return_cost (Subset.refl _) w.closed auth hj hl lt sent
    ((log.add_iff hl).mp ⟨_,add⟩)
  obtain ⟨_,target⟩ := hit.2.2
  have total := independent_updates log up pos target (Nat.succ_pos _) ne
  omega

theorem discrepancy (leak : Query.compromise b s ∈ t.log)
    (bad : Renewal.Lag k i t b s ∨ Renewal.Excess k i t b s) :
    5 + t.log.countP readOnly ≤ q := by
  rcases bad with lag|excess
  · have pos := run.log.toActual.event (Nat.succ_pos _) hit.2.2
    obtain ⟨j,hj,up,_,l,hl,lt,_,add⟩ := (Renewal.missing_pair run pos).mp lag.1
    exact return_budget run hit (pos.pos _ hj) up (lt.trans_le (Cone.le_event hl)).ne' lt add
  have pos := run.log.toActual.snapshot leak
  obtain ⟨j,hj,up,out,l,_,lt,_,add⟩ := (Renewal.missing_pair run pos).mp excess.missing
  exact return_budget run hit (pos.pos _ hj) up (fun eq ↦ out (eq ▸ mem_insert_self ..)) lt add

theorem visible_budget (on : Sum.inl b ∈ roster i t) (leak : Query.compromise b s ∈ t.log)
    (lit : Turns.visible t s)
    (bad : Scan.later t.log s b (Scan.lastAdd t.log s b) < k) : 7 ≤ q := by
  have limit := discrepancy run hit leak ((Renewal.split run hit on leak lit).mp bad)
  obtain ⟨_,_,ask⟩ := hit.2.1
  have low := two ask leak
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
