module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityFirst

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

theorem lookup_first (ledger : Ledger p (Reserve.ids m) t) (log : EntryLog t.dag t.log)
    (hit : Screen.Accept 1 i.val t) (mark : Mark hh p i t a) :
    First hh p i t (lookup (records t.log) t.dag (required hh i t) i).value := by
  simp only [lookup,first_value]
  cases ini : (List.finRange (m+1)).find? (required hh i t).initial with
  | some b => exact least_of_find ini
  | none =>
    have no := off_of_none ini
    cases pos : (List.finRange (q+1)).find?
        (fun u ↦ (row (records t.log) t.dag (required hh i t) i u).value) with
    | none =>
      rcases mark.2 with ⟨_,_,_,on⟩ | ⟨j,_,_,_,old⟩
      · exact (no _ on).elim
      exact (off_of_none pos j (row_of_old old)).elim
    | some r =>
      obtain ⟨on,low⟩ := least_of_find pos
      exact ⟨no,(row_exact ledger log hit).mp on,fun b lt _ old ↦ low b lt (row_of_old old)⟩

def inspect (h : Nat) (i : Slot q) (t : Transcript (User m)) : Tick (Key m q) :=
  let out := BoundedProfile.least h i t
  match out.value with
  | none => ⟨.inl 0,out.steps+2⟩
  | some M =>
    let r := extract t.log
    let key := lookup r.value t.dag M i
    ⟨key.value,out.steps+r.steps+key.steps+4⟩

theorem inspect_first (hh : 0 < h) (ledger : Ledger p (Reserve.ids m) t)
    (sep : Separate t) (log : EntryLog t.dag t.log) (len : t.log.length ≤ q+1)
    (good : EndFilter.scored (AncestorCheck.audit h 1 i) 1 t) :
    Screen.Accept 1 i.val t ∧ First hh p i t (inspect h i t).value := by
  obtain ⟨hit,cert⟩ := AncestorCheck.report hh Nat.zero_lt_one log len good
  have mark := ledger.mark sep log.toActual hit cert
  refine ⟨hit,?_⟩
  cases ok : (BoundedProfile.least h i t).value with
  | none =>
    have bad := (AncestorCheck.audit_value.mp good).2
    exact (bad (by simp only [AncestorCheck.locate,ok])).elim
  | some M =>
    have eq := (AncestorCheck.recovered hh ok).2
    simp only [inspect,ok,extract_value,← eq]
    exact lookup_first ledger log hit mark

end Priority

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
