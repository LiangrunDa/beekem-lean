module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityCost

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

abbrev slots (m : Nat) (i : Slot q) := (m+1)+i.val

def code (i : Slot q) : Key m q → Fin (slots m i)
  | .inl b => finSumFinEquiv (Sum.inl b)
  | .inr r =>
    if lt : r < i then finSumFinEquiv (Sum.inr ⟨r.val,lt⟩)
    else finSumFinEquiv (Sum.inl (0 : User m))

def parse (i : Slot q) (l : Fin (slots m i)) : Key m q :=
  Sum.map id (Fin.castLE i.isLt.le) (finSumFinEquiv.symm l)

theorem First.parse_code {l : Key m q} (yes : First hh p i t l) :
    parse i (code i l) = l := by
  cases l with
  | inl b => simp [code,parse]
  | inr r =>
    obtain ⟨_,old⟩ := yes.2.1
    rw [code,dite_eq_left old.lt,parse,Equiv.symm_apply_apply]
    rfl

theorem First.conflict {l : Key m q} (yes : First hh p i t l) :
    ¬ Permitted p (required hh i t).leaves t := by
  rintro ⟨off,all⟩
  cases l with
  | inl b => exact off b yes.1
  | inr j =>
    obtain ⟨b,old⟩ := yes.2.1
    exact Bool.noConfusion
      ((all j (TracePlan.mem_stale.mp old.stale).2.1 b old.issued).symm.trans old.read)

theorem First.author (log : Timing.Actual t.dag t.log)
    (yes : First hh p i t (.inr j)) :
    ∃! x, OldRead hh p i t x j := by
  obtain ⟨b,old⟩ := yes.2.1
  exact ⟨b,old,fun x other ↦ log.unique _ (Nat.succ_pos _) x b other.issued old.issued⟩

end Priority

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
