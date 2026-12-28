module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Instant (Permitted)
open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits)

variable {p : Instant.Rule (User m)} {M : Profile m q} {R : Tables m} {N : Nat}

def Safe (h : Nat) (p : Instant.Rule (User m)) (i : Slot q) (t : Transcript (User m)) :=
  ∀ M, (BoundedProfile.least h i t).value = some M → Permitted p M.leaves t

theorem Same.least (x : Same t r) (hh : 0 < h) (i : Slot q) :
    (BoundedProfile.least h i t).value = (BoundedProfile.least h i r).value := by
  have eq : (Replay.anchor t.log).value = (Replay.anchor r.log).value := by
    rw [Replay.anchor_value,Replay.anchor_value,x.log]
  by_cases small : (Replay.anchor t.log).value ≤ q+1
  · rw [BoundedProfile.least_value hh small,BoundedProfile.least_value hh (eq ▸ small),
      x.byLog,x.required hh]
  have large : ¬ (Replay.anchor r.log).value ≤ q+1 := eq ▸ small
  simp [BoundedProfile.least,small,large]

theorem Same.safe (x : Same t r) (hh : 0 < h) (p : Instant.Rule (User m)) (i : Slot q) :
    Safe h p i t ↔ Safe h p i r := by
  simp only [Safe,x.least hh,Permitted,x.update]

theorem unsafe_of_audit (hh : 0 < h) (ledger : Instant.Ledger p (Reserve.ids m) t)
    (sep : Instant.Separate t) (log : Timing.EntryLog t.dag t.log) (len : t.log.length ≤ q+1)
    (good : EndFilter.scored (AncestorCheck.audit h 1 i) 1 t) : ¬ Safe h p i t := by
  have bad := (Instant.Priority.inspect_first hh ledger sep log len good).2.conflict
  intro safe
  cases ok : (BoundedProfile.least h i t).value with
  | none =>
    exact (AncestorCheck.audit_value.mp good).2 (by simp only [AncestorCheck.locate,ok])
  | some M =>
    rw [(AncestorCheck.recovered hh ok).2] at bad
    exact bad (safe _ ok)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
