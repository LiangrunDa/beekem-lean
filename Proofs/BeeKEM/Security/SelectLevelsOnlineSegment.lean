module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineFixed
public import Proofs.BeeKEM.Security.SelectLevelsConeInputs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

variable {r : Transcript (User m)} {a b c : Nat}

abbrev Entry (m : Nat) := Nat × Roster.Event (User m)

def first (qs : List (Query (User m))) :=
  (Roster.events qs).find? (fun z ↦ decide (0 < z.1))

structure Segment (a : Nat) (t r : Transcript (User m)) : Prop where
  head : first t.log = first r.log
  bound : ∀ e, first t.log = some e → e.1 ≤ a
  past : ∀ j ≤ a, t.dag.past j = r.dag.past j
  search : ∀ p : Entry m → Bool, (∀ e, p e = true → 0 < e.1 ∧ e.1 ≤ a) →
    (Roster.events t.log).find? p = (Roster.events r.log).find? p

namespace Segment

theorem event (eq : Segment a t r) (pos : 0 < c) (le : c ≤ a) :
    Roster.eventAt t.log c = Roster.eventAt r.log c := by
  unfold Roster.eventAt
  rw [eq.search _ (fun e hit ↦ by rw [of_decide_eq_true hit]; exact ⟨pos,le⟩)]

theorem mem (eq : Segment a t r) (pos : 0 < c) (le : c ≤ a) (e : Roster.Event (User m)) :
    (c,e) ∈ Roster.events t.log ↔ (c,e) ∈ Roster.events r.log := by
  have search := eq.search (fun y ↦ decide (y = (c,e))) (fun y hit ↦ by
    rw [of_decide_eq_true hit]
    exact ⟨pos,le⟩)
  have same := congrArg (· = none) search
  simp only [List.find?_eq_none,decide_eq_true_eq] at same
  exact not_iff_not.mp ⟨fun no hr ↦ (show ∀ y ∈ Roster.events r.log, y ≠ (c,e) from
    same ▸ (fun _ hm he ↦ no (he ▸ hm))) _ hr rfl,
    fun no ht ↦ (show ∀ y ∈ Roster.events t.log, y ≠ (c,e) from
    same.symm ▸ (fun _ hm he ↦ no (he ▸ hm))) _ ht rfl⟩

theorem issued (eq : Segment a t r) (le : i.val+1 ≤ a) :
    Evidence.issued t i = Evidence.issued r i := by
  apply Bool.eq_iff_iff.mpr
  rw [Evidence.issued_iff,Evidence.issued_iff]
  apply exists_congr
  intro x
  rw [← Roster.update_log,← Roster.update_log]
  exact eq.mem (Nat.succ_pos _) le _

theorem stamp (eq : Segment a t r) (clean : ∀ j, 0 ∉ t.dag.past j)
    (pos : 0 < c) (le : c ≤ a) : Cone.stamp c t = Cone.stamp c r := by
  have common : r.dag.atEvent c = t.dag.atEvent c := by
    rw [DAG.atEvent,DAG.atEvent,eq.past _ le]
  funext j
  rw [Cone.stamp,Cone.stamp,common]
  split
  · rename_i hj
    have valid : 0 < j ∧ j ≤ a := by
      rcases Finset.mem_insert.mp hj with rfl | old
      · exact ⟨pos,le⟩
      exact ⟨Nat.pos_of_ne_zero (fun z ↦ clean c (z ▸ old)),(t.dag.ranked old).le.trans le⟩
    rw [eq.past _ valid.2,eq.event valid.1 valid.2]
  rfl

theorem founder (eq : Segment a t r) (clean : ∀ j, 0 ∉ t.dag.past j)
    (pos : 0 < c) (up : IsUpdate t.log c) :
    HeaderLog.founder t.dag t.log = HeaderLog.founder r.dag r.log := by
  unfold HeaderLog.founder
  change (Roster.creator t.dag t.log (((first t.log).map Prod.fst).getD 0)).getD 0 =
    (Roster.creator r.dag r.log (((first r.log).map Prod.fst).getD 0)).getD 0
  rw [← eq.head]
  cases e : first t.log with
  | none =>
    obtain ⟨x,hx⟩ := up
    exact (List.find?_eq_none.mp e (c,.update x) (Roster.update_log.mpr hx)
      (decide_eq_true pos)).elim
  | some z =>
    unfold first at e
    have hit := List.find?_some e
    have p : 0 < z.1 := of_decide_eq_true hit
    exact congrArg (fun x ↦ x.getD 0) (Cone.creator_eq (eq.stamp clean p (eq.bound z e)))

theorem through (eq : Segment a t r) (clean : ∀ j, 0 ∉ t.dag.past j) :
    Through q h a t r := by
  intro i lt
  have idx := eq.issued (i := i) lt
  by_cases yes : Evidence.issued t i = true
  · have found := eq.founder clean (Nat.succ_pos _) (Evidence.issued_iff.mp yes)
    have same := eq.stamp clean (Nat.succ_pos _) lt
    have rows := Cone.replay_eq (HeaderLog.label (Evidence.separate m q h)) same found (q+1)
      (i.val+1) (Finset.mem_insert_self ..)
    simp only [Evidence.byLog,Evidence.observe,Evidence.view,HeaderLog.peerRows,idx,rows]
  · simp only [Evidence.byLog,Evidence.observe,Evidence.view,← idx,ite_eq_right yes]

end Segment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
