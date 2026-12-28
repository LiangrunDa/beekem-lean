module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkOld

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

def Mark (hh : 0 < h) (p : Rule (User m)) (i : Slot q) (t : Transcript (User m))
    (a : Token m q) : Prop :=
  let x := a.2.2.1
  a.2.2.2.1.val = 0 ∧
  ((a.1 = none ∧ a.2.2.2.2 = 0 ∧
      (Scan.leaks t.log)[a.2.1.val]? = some (x,∅) ∧ (required hh i t).initial x = true) ∨
    ∃ j, a.1 = some j ∧ a.2.2.2.2 = 1 ∧
      (Scan.leaks t.log)[a.2.1.val]? = some (x,t.dag.atEvent (j.val+1)) ∧ OldRead hh p i t x j)

theorem empty_grade {r : Fin 3}
    (why : Cause hh 1 i t x ∅ none r) : r = 0 := by
  have no : ¬ Turns.visible t ∅ := by simp [Turns.visible]
  rcases why with ⟨eq,_⟩|⟨_,_,lit,_⟩|⟨_,_,late,_⟩
  · exact eq
  · exact (no lit).elim
  have zero := Turns.zero_of_blind (b := x) no
  omega

theorem Ledger.mark (ledger : Ledger p (Reserve.ids m) t)
    (sep : Separate t) (log : Timing.Actual t.dag t.log) (hit : Screen.Accept 1 i.val t)
    (cert : Report hh 1 i t a) : Mark hh p i t a := by
  obtain ⟨ready,s,get,bad,eq,why⟩ := cert
  have leak := Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨a.2.1.val,get⟩)
  refine ⟨eq ▸ (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad.2)),?_⟩
  cases on : a.1 with
  | none =>
    rw [on] at bad why
    have empty := ledger.empty sep leak bad.2
    subst s
    exact .inl ⟨rfl,empty_grade why,get,bad.1⟩
  | some j =>
    rw [on] at bad why
    obtain ⟨rfl,stage,old⟩ := ledger.old_read log hit leak bad why
    exact .inr ⟨j,rfl,stage,get,old⟩

theorem Mark.conflict (yes : Mark hh p i t a) :
    ¬ Permitted p (required hh i t).leaves t := by
  rintro ⟨initial,rows⟩
  rcases yes.2 with ⟨_,_,_,on⟩ | ⟨j,_,_,_,old⟩
  · exact initial _ on
  exact Bool.noConfusion ((rows j (TracePlan.mem_stale.mp old.stale).2.1 _ old.issued).symm.trans old.read)

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
