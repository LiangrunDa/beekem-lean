module

public import Proofs.BeeKEM.Security.PhaseTrafficGuardPrefix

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

theorem leaf_iff (ok : Replayed t) (le : j ≤ i) :
    RosterInitial t.dag t.log j b ↔ RosterInitial (graph t i) (part t i) j b := by
  have hi := Nat.succ_le_succ (show j.val ≤ i.val from le)
  have past : (graph t i).past (j.val+1) = t.dag.past (j.val+1) :=
    (ok.decoded i _ (Nat.succ_pos _) hi).symm
  constructor
  · rintro ⟨⟨u,hit,ne,_,cold⟩,tag⟩
    have up : IsUpdate t.log (j.val+1) := ⟨u,hit⟩
    refine ⟨⟨u,(update_iff ok (Nat.succ_pos _) hi).mpr hit,ne,entered ..,?_⟩,
      (source_eq ok up le _).symm.trans tag⟩
    rw [past]
    rintro ⟨l,old,pos,rot,newest⟩
    refine cold ⟨l,old,pos,(update_iff ok pos ((t.dag.ranked old).le.trans hi)).mp rot,?_⟩
    intro e mem a add
    exact newest _ mem a ((add_iff ok (ok.positive _ (Nat.succ_pos _) up _ mem)
      ((t.dag.ranked mem).le.trans hi)).mpr add)
  · rintro ⟨⟨u,hit,ne,_⟩,tag⟩
    have sent := (update_iff ok (Nat.succ_pos _) hi).mp hit
    have up : IsUpdate t.log (j.val+1) := ⟨u,sent⟩
    have same := (source_eq ok up le _).trans tag
    exact ⟨⟨u,sent,ne,ok.cold _ (Nat.succ_pos _) up _ same⟩,same⟩

theorem last_iff (ok : Replayed t) (le : j ≤ i) (up : IsUpdate t.log (j.val+1)) :
    Archive.LastRotation t.dag t.log (j.val+1) b e ↔
      Archive.LastRotation (graph t i) (part t i) (j.val+1) b e := by
  have hi := Nat.succ_le_succ (show j.val ≤ i.val from le)
  have past : (graph t i).past (j.val+1) = t.dag.past (j.val+1) :=
    (ok.decoded i _ (Nat.succ_pos _) hi).symm
  simp only [Archive.LastRotation,DAG.atEvent,past]
  refine and_congr_right fun _ ↦ forall_congr' fun l ↦ forall_congr' fun mem ↦ ?_
  obtain ⟨pos,lt⟩ := ok.toGround.range up mem
  rw [update_iff ok pos (lt.trans hi)]

theorem edge_iff (ok : Replayed t) (le : j ≤ i) :
    RosterRow t.dag t.log j l ↔ RosterRow (graph t i) (part t i) j l := by
  have hi := Nat.succ_le_succ (show j.val ≤ i.val from le)
  have past : (graph t i).past (j.val+1) = t.dag.past (j.val+1) :=
    (ok.decoded i _ (Nat.succ_pos _) hi).symm
  unfold RosterRow
  refine exists_congr fun u ↦ exists_congr fun v ↦ ?_
  rw [update_iff ok (Nat.succ_pos _) hi,past]
  refine and_congr_right fun sent ↦ and_congr_right fun _ ↦ and_congr_right fun old ↦ ?_
  have up : IsUpdate t.log (j.val+1) := ⟨u,sent⟩
  rw [update_iff ok (Nat.succ_pos _) ((t.dag.ranked old).le.trans hi),
    last_iff ok le up, source_eq ok up le v]

theorem depends_iff (ok : Replayed t) :
    RosterDepends t.dag t.log i j ↔ RosterDepends (graph t i) (part t i) i j := by
  constructor <;> intro path
  · induction path with
    | refl => exact .refl
    | tail path step prior =>
      exact prior.tail ((edge_iff ok (RosterDepends.depends path).le).mp step)
  · induction path with
    | refl => exact .refl
    | tail path step prior =>
      exact prior.tail ((edge_iff ok (RosterDepends.depends path).le).mpr step)

theorem need_iff (ok : Replayed t) :
    RosterNeeds t.dag t.log i b ↔ RosterNeeds (graph t i) (part t i) i b := by
  unfold RosterNeeds
  refine exists_congr fun u ↦ ?_
  rw [← depends_iff ok]
  exact and_congr_right fun path ↦ leaf_iff ok path.depends.le

theorem least_eq (ok : Replayed t) (i : Wide.Slot q) :
    rosterLeast t.dag t.log i = rosterLeast (graph t i) (part t i) i := by
  apply Mask.mk.injEq _ _ _ _ |>.mpr
  constructor
  · change (rosterLeast t.dag t.log i).initial = (rosterLeast (graph t i) (part t i) i).initial
    funext b
    rw [Bool.eq_iff_iff,rosterLeast_initial,rosterLeast_initial]
    exact need_iff ok
  · change (rosterLeast t.dag t.log i).row = (rosterLeast (graph t i) (part t i) i).row
    funext l
    rw [Bool.eq_iff_iff,rosterLeast_row,rosterLeast_row]
    exact depends_iff ok

end Guard
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
