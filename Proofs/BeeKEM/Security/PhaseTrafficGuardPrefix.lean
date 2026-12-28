module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierPrefix
public import Proofs.BeeKEM.Security.CommonPackFeatureCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Guard

open Wide.Select.Common.Pack
open Learning (Replayed Ground)
variable {B W p : Nat} {l : Wide.Slot q}

theorem shorter (ok : Serial d qs) (lo : d ≤ j.val+1) (le : j ≤ i) :
    throughRow j (throughRow i qs) = throughRow j qs := by
  induction qs generalizing d with
  | nil => rfl
  | cons a xs ih =>
    rw [throughRow,throughRow,throughRow]
    cases done : endsAt j a with
    | true => simp
    | false =>
      obtain ⟨bound,r,small,tail⟩ := ok.skip lo done
      have off : endsAt i a ≠ true := fun hit ↦
        bound.not_gt ((Nat.lt_succ_of_le (show j.val ≤ i.val from le)).trans_eq
          ((endsAt_iff i a).mp hit).symm)
      simp only [ite_eq_right off,Bool.false_eq_true,↓reduceIte,ih tail small]

def complete (xs : List (Query (User m))) :=
  ((List.finRange (m+1)).map fun u ↦ Query.create u 0) ++ xs

theorem entered (xs : List (Query (User m))) (s : View) (x : User m) :
    Entered (complete xs) s x := .inl (List.mem_append_left _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))

@[simp] theorem complete_update : Query.update a d ∈ complete qs ↔ Query.update a d ∈ qs := by
  simp [complete]

@[simp] theorem complete_add : Query.add a b d ∈ complete qs ↔ Query.add a b d ∈ qs := by
  simp [complete]

@[simp] theorem complete_leak : Query.compromise a s ∈ complete qs ↔ Query.compromise a s ∈ qs := by
  simp [complete]

open Roster

theorem complete_events (qs : List (Query (User m))) : Roster.events (complete qs) = Roster.events qs := by
  have empty (xs : List (User m)) : (xs.map fun u ↦ Query.create u 0).filterMap Roster.item = [] := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp only [complete,Roster.events,List.filterMap_append,empty,List.nil_append]

abbrev graph (t : Transcript (User m)) (i : Wide.Slot q) := Bands.decode (throughRow i t.log)
abbrev part (t : Transcript (User m)) (i : Wide.Slot q) := complete (throughRow i t.log)

theorem update_iff (ok : Replayed t) (pos : 0 < d) (hi : d ≤ i.val+1) :
    Query.update a d ∈ part t i ↔ Query.update a d ∈ t.log := by
  rw [part,complete_update,ok.serial.through_iff (r := .update a d) pos,issued,and_iff_left hi]

theorem add_iff (ok : Replayed t) (pos : 0 < d) (hi : d ≤ i.val+1) :
    Query.add a b d ∈ part t i ↔ Query.add a b d ∈ t.log := by
  rw [part,complete_add,ok.serial.through_iff (r := .add a b d) pos,issued,and_iff_left hi]

theorem event_eq (ok : Replayed t) (up : IsUpdate t.log (j.val+1))
    (le : j ≤ i) (pos : 0 < d) (hi : d ≤ j.val+1) :
    eventAt t.log d = eventAt (part t i) d := by
  obtain ⟨u,hit⟩ := up
  obtain ⟨rest,split⟩ := through_prefix i t.log
  have serial : Serial 1 (throughRow i t.log ++ rest) := split.symm ▸ ok.serial
  have mem : Query.update u (j.val+1) ∈ throughRow i t.log :=
    (ok.serial.through_update _).mpr ⟨hit,le⟩
  rw [part,eventAt,eventAt,complete_events]
  exact (congrArg (fun log ↦ Roster.eventAt log d) split.symm).trans
    (Renew.BranchRule.event_prefix serial mem pos hi)

theorem labels (ok : Replayed t) (up : IsUpdate t.log (j.val+1)) (le : j ≤ i) :
    stamp t.dag t.log (j.val+1) = stamp (graph t i) (part t i) (j.val+1) := by
  have hi := Nat.succ_le_succ (show j.val ≤ i.val from le)
  have prior : t.dag.past (j.val+1) = (graph t i).past (j.val+1) :=
    ok.decoded i _ (Nat.succ_pos _) hi
  have event (c) (mem : c ∈ t.dag.atEvent (j.val+1)) :
      eventAt t.log c = eventAt (part t i) c := by
    obtain ⟨lo,lt⟩ := ok.toGround.range up mem
    exact event_eq ok up le lo lt
  have eq : t.dag.atEvent (j.val+1) = (graph t i).atEvent (j.val+1) := by
    rw [DAG.atEvent,DAG.atEvent,prior]
  have root : creator t.dag t.log (j.val+1) = creator (graph t i) (part t i) (j.val+1) := by
    have same : Roster.first t.dag (j.val+1) = Roster.first (graph t i) (j.val+1) :=
      le_antisymm (Finset.min'_le _ _ (eq.symm ▸ Roster.first_mem (graph t i) _))
        (Finset.min'_le _ _ (eq ▸ Roster.first_mem t.dag _))
    rw [creator,creator,event _ (Roster.first_mem ..),same]
  have replay := Renew.BranchRule.replay_eq (s := t.dag.past (j.val+1)) root
    (fun e old ↦ ok.decoded i e (ok.positive _ (Nat.succ_pos _) up _ old)
      ((t.dag.ranked old).le.trans hi))
    (fun _ old ↦ event _ (Finset.mem_insert_of_mem old))
  rw [stamp,stamp,replay,prior]

theorem source_eq (ok : Replayed t) (up : IsUpdate t.log (j.val+1)) (le : j ≤ i) (x : User m) :
    Roster.source t.dag t.log (j.val+1) x =
      Roster.source (graph t i) (part t i) (j.val+1) x := by
  rw [Roster.source,Roster.source,← labels ok up le]
  cases tag : stamp t.dag t.log (j.val+1) x with
  | none => rfl
  | some idx =>
    cases idx with
    | zero => rfl
    | succ p =>
      have old := ok.prior _ (Nat.succ_pos _) up _ _ tag
      obtain ⟨lo,hi⟩ := ok.toGround.range up (Finset.mem_insert_of_mem old)
      simp only [Option.map_some,Roster.entry,event_eq ok up le lo hi]

end Guard
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
