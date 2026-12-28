module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyDecode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide Wide.Select Wide.Select.Common.Pack

variable {U : Type} {m q : Nat} {i j : Wide.Slot q} {t : Transcript (User m)}

namespace Journal

theorem event (qs : List (Query U)) {d : Nat} (pos : 0 < d) :
    Roster.eventAt qs d = Roster.eventAt (key qs) d := by
  rw [Roster.eventAt,Roster.eventAt,Roster.events,Roster.events,key,
    List.find?_filterMap,List.find?_filterMap,List.find?_filter]
  have same : (fun r : Query U ↦ (Roster.item r).any (fun a ↦ decide (a.1 = d))) =
      (fun r ↦ decide (keep r = true ∧ (Roster.item r).any (fun a ↦ decide (a.1 = d)) = true)) := by
    funext r
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    refine ⟨fun yes ↦ ⟨?_,yes⟩,And.right⟩
    apply keep_of_pos
    cases r <;> simp [Roster.item] at yes <;> exact pos.trans_eq yes.symm
  rw [← same]

def word (i : Wide.Slot q) (t : Transcript (User m)) := key (throughRow i t.log)

theorem kept {u : User m} {e : Nat} (order : Serial 1 t.log) (lo : 0 < e) (hi : e ≤ i.val+1) :
    Query.update u e ∈ word i t ↔ Query.update u e ∈ t.log := by
  rw [word,key,List.mem_filter,order.through_iff (r := .update u e) lo,
    keep_of_pos (r := .update u e) lo,issued,and_iff_left hi,and_iff_left rfl]

end Journal

namespace Replayed

open Journal Roster

variable (ok : Replayed t) (up : IsUpdate t.log (i.val+1))
include ok

theorem past (i : Wide.Slot q) :
    t.dag.past (i.val+1) = (decode (word i t)).past (i.val+1) :=
  ok.decoded i _ (Nat.succ_pos _) le_rfl

theorem atEvent (i : Wide.Slot q) :
    t.dag.atEvent (i.val+1) = (decode (word i t)).atEvent (i.val+1) := by
  rw [DAG.atEvent,DAG.atEvent,ok.past i]

include up

theorem recorded {e : Nat} (mem : e ∈ t.dag.atEvent (i.val+1)) :
    eventAt t.log e = eventAt (word i t) e := by
  obtain ⟨lo,hi⟩ := ok.range up mem
  exact (ok.event up lo hi).trans (Journal.event _ lo)

theorem stamp_eq :
    stamp t.dag t.log (i.val+1) = stamp (decode (word i t)) (word i t) (i.val+1) := by
  have eq := ok.atEvent i
  have root : creator t.dag t.log (i.val+1) =
      creator (decode (word i t)) (word i t) (i.val+1) := by
    have same : Roster.first t.dag (i.val+1) =
        Roster.first (decode (word i t)) (i.val+1) :=
      le_antisymm (Finset.min'_le _ _ (eq.symm ▸ Roster.first_mem (decode (word i t)) _))
        (Finset.min'_le _ _ (eq ▸ Roster.first_mem t.dag _))
    rw [creator,creator,ok.recorded up (Roster.first_mem ..),same]
  have replay := Renew.BranchRule.replay_eq (s := t.dag.past (i.val+1)) root
    (fun e old ↦ ok.decoded i e (ok.positive _ (Nat.succ_pos _) up _ old) (t.dag.ranked old).le)
    (fun _ old ↦ ok.recorded up (Finset.mem_insert_of_mem old))
  rw [stamp,stamp,replay,ok.past i]

theorem source_eq (b : User m) :
    Roster.source t.dag t.log (i.val+1) b =
      Roster.source (decode (word i t)) (word i t) (i.val+1) b := by
  rw [Roster.source,Roster.source,← ok.stamp_eq up]
  cases tag : stamp t.dag t.log (i.val+1) b with
  | none => rfl
  | some idx =>
    cases idx with
    | zero => rfl
    | succ z =>
      have old := ok.prior _ (Nat.succ_pos _) up _ _ tag
      simp only [Option.map_some,Roster.entry,ok.recorded up (Finset.mem_insert_of_mem old)]

theorem latest_iff (b : User m) (j : Wide.Slot q) :
    Archive.LastRotation (decode (word i t)) (word i t) (i.val+1) b (j.val+1) ↔
    Archive.LastRotation t.dag t.log (i.val+1) b (j.val+1) := by
  rw [Archive.LastRotation,Archive.LastRotation,← ok.atEvent i]
  refine and_congr_right fun _ ↦ forall_congr' fun e ↦ forall_congr' fun he ↦ ?_
  obtain ⟨lo,hi⟩ := ok.range up he
  rw [kept ok.serial lo hi]

end Replayed

end Proofs.BeeKEM.Security.Live.Phase.Learning
