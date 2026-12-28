module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityCheck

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
open AncestorCheck (probe probe_iff probe_steps probeFee probe_poly allowed)
variable {M : Profile m q} {R : Tables m} {N : Nat}

theorem old_iff (ledger : Ledger p (Reserve.ids m) t) (run : Replay.RealLog q hh 1 t)
    (hit : Screen.Accept 1 i.val t) :
    OldRead hh p i t x j ↔
      (required hh i t).leaves.row j = true ∧ Query.update x (j.val+1) ∈ t.log ∧
        p x (j.val+1) = false := by
  refine ⟨fun old ↦ ⟨(TracePlan.mem_stale.mp old.stale).2.1,old.issued,old.read⟩,?_⟩
  rintro ⟨on,rot,read⟩
  have leak := ledger.all _ _ rot (Nat.succ_pos _) read
  have bad : clash (required hh i t) t 1 x (t.dag.atEvent (j.val+1)) (some j) :=
    ⟨⟨on,mem_insert_self ..,rot⟩,by simp only [age,last_has_zero,Nat.zero_lt_one]⟩
  have ok := AncestorCheck.allowed_clash run hit leak bad
  exact (ledger.old_read run.log.toActual hit leak bad
    (AncestorCheck.cause run.log hit leak Nat.zero_lt_one bad ok
      (AncestorCheck.stage_step run.log hit leak))).2.2

theorem first_row (ledger : Ledger p (Reserve.ids m) t) (run : Replay.RealLog q hh 1 t)
    (hit : Screen.Accept 1 i.val t) :
    First hh p i t (.inr j) ↔
      (∀ a, (required hh i t).initial a ≠ true) ∧
      (required hh i t).leaves.row j = true ∧
      (∃ x, Query.update x (j.val+1) ∈ t.log ∧ p x (j.val+1) = false) ∧
      ∀ u, u < j → (required hh i t).leaves.row u = true →
        ∀ b, Query.update b (u.val+1) ∈ t.log → p b (u.val+1) = true := by
  constructor
  · rintro ⟨off,⟨b,old⟩,prior⟩
    obtain ⟨on,issued,read⟩ := (old_iff ledger run hit).mp old
    refine ⟨off,on,⟨b,issued,read⟩,fun u lt earlier x rot ↦ ?_⟩
    by_contra no
    exact prior u lt x ((old_iff ledger run hit).mpr ⟨earlier,rot,Bool.eq_false_iff.mpr no⟩)
  rintro ⟨off,on,⟨x,rot,read⟩,prior⟩
  refine ⟨off,⟨x,(old_iff ledger run hit).mpr ⟨on,rot,read⟩⟩,fun u lt b old ↦ ?_⟩
  obtain ⟨earlier,issued,take⟩ := (old_iff ledger run hit).mp old
  exact Bool.noConfusion ((prior u lt earlier b issued).symm.trans take)

end Priority

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
