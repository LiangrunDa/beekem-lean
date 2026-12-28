module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierIndex
public import Proofs.BeeKEM.Security.PhaseLearningSteadyDecode
public import Proofs.BeeKEM.Security.CommonPackSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

open Wide.Select.Common.Pack

variable {r h : Nat}

open Learning (Replayed)

variable {c : Table m q r}

def permitAt (c : Table m q r) (x : User m) (e : Nat) : Bool :=
  (List.finRange r).all fun l ↦ decide ((c.2 l).1 = x → e ≤ (c.2 l).2.val)

theorem permitAt_iff : permitAt c x e = true ↔ PermitAt c x e := by
  simp only [permitAt,List.all_eq_true,List.mem_finRange,forall_true_left,decide_eq_true_eq,PermitAt]

def checkRow (c : Table m q r) (v : View) : Query (User m) → Bool
  | .update u l => if 0 < l ∧ l ∈ v then permitAt c u l else true
  | _ => true

theorem all_rows (xs : List (Query (User m))) (v : View) :
    xs.all (checkRow c v) = true ↔
      ∀ l ∈ v, 0 < l → ∀ u, Query.update u l ∈ xs → PermitAt c u l := by
  rw [List.all_eq_true]
  constructor
  · intro ok l mem pos u rot
    simpa [checkRow,pos,mem,permitAt_iff] using ok _ rot
  intro ok y hy
  cases y with
  | update u l =>
    by_cases active : 0 < l ∧ l ∈ v
    · exact (ite_eq_left active).trans (permitAt_iff.mpr (ok _ active.2 active.1 u hy))
    · exact ite_eq_right active
  | _ => rfl

def test (c : Table m q r) (i : Wide.Slot q) (xs : List (Query (User m))) : Bool :=
  decide (i.val+1 ≤ c.1.val) &&
    xs.all (checkRow c ((Learning.Journal.decode (Learning.Journal.key xs)).atEvent (i.val+1)))

def program (m q r : Nat) : Online m q (groups m q r) where
  initial idx _ := decide (0 < (decode idx).1.val)
  read idx := test (decode idx)

def select (idx : Fin (groups m q r)) (t : Transcript (User m)) : Mask m q :=
  ((program m q r).planWith throughRow).selected idx t

def Pass (c : Table m q r) (t : Transcript (User m)) (d : Nat) : Prop :=
  d ≤ c.1.val ∧ ∀ e ∈ t.dag.atEvent d, 0 < e → ∀ x, Query.update x e ∈ t.log → PermitAt c x e

theorem test_iff (replay : Replayed t) :
    test c i (throughRow i t.log) = true ↔ Pass c t (i.val+1) := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,all_rows,Pass]
  apply and_congr_right
  intro _
  have same := replay.decoded i (i.val+1) (Nat.succ_pos _) le_rfl
  simp only [DAG.atEvent,← same]
  refine forall_congr' fun l ↦ forall_congr' fun prior ↦ forall_congr' fun pos ↦
    forall_congr' fun u ↦ ?_
  have le : l ≤ i.val+1 := (Finset.mem_insert.mp prior).elim Eq.le (fun h ↦ (t.dag.ranked h).le)
  rw [replay.serial.through_iff (r := .update u l) pos,issued,and_iff_left le]

theorem selected {idx : Fin (groups m q r)} (replay : Replayed t) :
    (select idx t).row i = true ↔ Pass (decode idx) t (i.val+1) :=
  test_iff replay

theorem initial {idx : Fin (groups m q r)} :
    (select idx t).initial x = true ↔ 0 < (decode idx).1.val :=
  ⟨of_decide_eq_true,fun h ↦ decide_eq_true h⟩

theorem Pass.down (ok : Pass c t d) (hist : e ∈ t.dag.past d) : Pass c t e :=
  ⟨(t.dag.ranked hist).le.trans ok.1, fun _ mem ↦ ok.2 _
    (t.dag.event_subset (t.dag.event_closed _) (Finset.mem_insert_of_mem hist) mem)⟩

theorem rostered (idx : Fin (groups m q r)) (replay : Replayed t) :
    (select idx t).Rostered t.dag t.log := by
  intro a mark
  have passed := (selected replay).mp mark
  exact ⟨fun _ _ ↦ initial.mpr ((Nat.succ_pos _).trans_le passed.1),
    fun _ edge ↦ (selected replay).mpr (passed.down edge.before)⟩

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
