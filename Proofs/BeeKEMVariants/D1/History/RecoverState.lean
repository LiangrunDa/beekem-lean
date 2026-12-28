module

public import Proofs.BeeKEMVariants.D1.History.RecoverRead

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Recover

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Stage Birth

variable {Q M n : ℕ} {q : Fin Q} {α β γ A : Type}
    (tr : Trace Q M α β γ A) {a : Variants.C1.Event (Fin M)}

private def item (j : ℕ) :=
  (j,(lookup tr.flags j).map fun b ↦ (tr.lane (member M b)).1.pair.2)

private theorem held_eq (le : n ≤ Q) (x : Fin M) :
    heldAt tr n x = (D1Recovery.ids (tr.base n).state.hist x tr.k).map (item tr) := by
  apply List.map_congr_left
  intro j hj
  obtain ⟨b,_,born,now⟩ := (tr.sound n le).old
    ((tr.base n).state.hist.sub x (D1Recovery.id_row hj).1)
  simp only [item,born,now]

theorem held_initial (x : Fin M) : heldAt tr 0 x = [] := by
  rw [held_eq tr (Nat.zero_le Q),Trace.base,tr.start]
  have empty : rows (History.empty tr.anchor).event ((History.empty tr.anchor).inbox x) x = ∅ :=
    Finset.eq_empty_of_forall_notMem fun _ h ↦ Finset.notMem_empty _ (Finset.mem_filter.mp h).1
  change (D1Recovery.ids (History.empty tr.anchor) x tr.k).map _ = _
  simp [D1Recovery.ids,Retention.keep,empty]

theorem held_posted (pub : tr.Posted q a) (x : Fin M) :
    heldAt tr (q.val+1) x =
      if a.row = some x then
        (Retention.last tr.k).registerKey (heldAt tr q.val x)
          ((tr.idx q).state.hist.rank,some (tr.lane (member M q)).1.pair.2)
      else heldAt tr q.val x := by
  let g := (tr.idx q).state.hist
  have sub : rows g.event (g.inbox x) x ⊆ g.seen := (Finset.filter_subset _ _).trans (g.sub x)
  have first : item tr g.rank = (g.rank,some (tr.lane (member M q)).1.pair.2) := by
    rw [item,tr.birth pub]
    rfl
  rw [held_eq tr q.isLt,held_eq tr q.isLt.le,tr.ending,Trace.after,
    (Stage.Index.send q pub).1,← tr.old]
  change (D1Recovery.ids (g.publish a) x tr.k).map (item tr) =
    if a.row = some x then (Retention.last tr.k).registerKey
      ((D1Recovery.ids g x tr.k).map (item tr)) (g.rank,some (tr.lane (member M q)).1.pair.2)
    else (D1Recovery.ids g x tr.k).map (item tr)
  rw [D1Recovery.ids,D1Recovery.ids,History.publish_rows]
  split
  · unfold Retention.keep
    rw [Finset.sort_insert (· ≥ ·) (fun _ h ↦ (g.before (sub h)).le)
      (fun h ↦ g.fresh (sub h))]
    simp only [first,List.map_take,List.map_cons]
    exact (Retention.register_trim (.last tr.k)
      (((rows g.event (g.inbox x) x).sort (· ≥ ·)).map (item tr))
      (g.rank,some (tr.lane (member M q)).1.pair.2)).symm
  rfl

theorem held_pass (off : (tr.idx q).event (tr.cmd q) = none) (x : Fin M) :
    heldAt tr (q.val+1) x = heldAt tr q.val x := by
  rw [held_eq tr q.isLt,held_eq tr q.isLt.le,tr.ending,Trace.after,
    Stage.Index.history,← tr.old]
  unfold Stage.Index.event at off
  cases h : (tr.idx q).plan (tr.cmd q) with
  | publish _ => simp [h] at off
  | receive _ _ => simp only [Ledger.nextHist,D1Recovery.ids,History.receive_rows]
  | _ => rfl

theorem held_step (q : Fin Q) (x : Fin M) :
    heldAt tr (q.val+1) x =
      if ((tr.idx q).event (tr.cmd q)).bind Event.row = some x then
        (Retention.last tr.k).registerKey (heldAt tr q.val x)
          ((tr.idx q).state.hist.rank,some (tr.lane (member M q)).1.pair.2)
      else heldAt tr q.val x := by
  cases hit : (tr.idx q).event (tr.cmd q) with
  | none => simpa using held_pass tr hit x
  | some a => exact held_posted tr hit x

end BeeKEMVariants.Dynamic.Recover
end
