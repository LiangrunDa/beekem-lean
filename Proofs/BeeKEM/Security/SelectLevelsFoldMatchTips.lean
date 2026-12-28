module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchBounded

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

open TracePlan
open Instant (Ledger Mark OldRead)
open AncestorCheck (Token)

variable {hh : 0 < h} {e : Nat} {a : Token m q}

theorem forced (ledger : Ledger p (Reserve.ids m) t) (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept 1 i.val t) (pos : 0 < last i t x) :
    p x (last i t x) = true := by
  by_contra no
  have up := (Reserve.tip_mem pos).2
  have bad := Reserve.age log hit.1.1 hit.2.1
    (ledger.all x _ up pos (Bool.eq_false_iff.mpr no)) (mem_insert_self ..) up rfl
  rw [Instant.last_has_zero] at bad
  exact Nat.not_succ_le_zero _ bad

theorem writer (ledger : Ledger p (Reserve.ids m) t) (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept 1 i.val t) (up : Query.update x (i.val+1) ∈ t.log) :
    p x (i.val+1) = true := by
  have eq : last i t x = i.val+1 := Reserve.tip_le.antisymm (Reserve.le_tip (mem_insert_self ..) up)
  rw [← eq]
  exact forced ledger log hit (eq.symm ▸ Nat.zero_lt_succ _)

theorem Matching.agree {t' : Transcript (User m)} (ok : Matching p)
    (l : Ledger p (Reserve.ids m) t) (r : Ledger p (Reserve.ids m) t')
    (lt : Timing.Actual t.dag t.log) (rt : Timing.Actual t'.dag t'.log)
    (yes : Screen.Accept 1 i.val t) (yes' : Screen.Accept 1 i.val t')
    (up : Query.update x (i.val+1) ∈ t.log) (up' : Query.update b (i.val+1) ∈ t'.log) :
    x = b :=
  ok.2 _ _ _ (Nat.zero_lt_succ _) (writer l lt yes up) (writer r rt yes' up')

theorem Matching.equal {t' : Transcript (User m)} (ok : Matching p)
    (l : Ledger p (Reserve.ids m) t) (r : Ledger p (Reserve.ids m) t')
    (lt : Timing.Actual t.dag t.log) (rt : Timing.Actual t'.dag t'.log)
    (yes : Screen.Accept 1 i.val t) (yes' : Screen.Accept 1 i.val t')
    (pos : 0 < last i t x) (pos' : 0 < last i t' x) :
    last i t x = last i t' x :=
  ok.1 x _ _ pos pos' (forced l lt yes pos) (forced r rt yes' pos')

theorem after_old (ledger : Ledger p (Reserve.ids m) t) (run : Replay.RealLog q hh 1 t)
    (hit : Screen.Accept 1 i.val t) (old : OldRead hh p i t x j) :
    j.val+1 < last i t x ∧ j.val+1 ∈ t.dag.past (last i t x) ∧
      p x (last i t x) = true := by
  have le : j.val+1 ≤ last i t x :=
    Reserve.le_tip (mem_insert_of_mem (Instant.earlier_update old.miss)) old.issued
  have pos := (Nat.zero_lt_succ _).trans_le le
  have yes := forced ledger run.log.toActual hit pos
  have lt := lt_of_le_of_ne le (fun eq ↦ by rw [← eq,old.read] at yes; contradiction)
  have seen := (run.log.ordered x _ _ (Nat.zero_lt_succ _) pos old.issued
    (Reserve.tip_mem pos).2).resolve_right (fun h ↦ lt.not_ge ((mem_insert.mp h).elim
      Eq.le (fun h ↦ (t.dag.ranked h).le)))
  exact ⟨lt,(mem_insert.mp seen).resolve_left lt.ne,yes⟩

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
