module

public import Proofs.BeeKEMVariants.D1.Machine.RingDirectory
public import Proofs.BeeKEMVariants.D1.History.Correct
public import Proofs.BeeKEMVariants.D1.History.RecoverState

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Stage Birth

variable {Q M n k i j : ℕ} {q : Fin Q} {α β γ A : Type}
    (tr : Trace Q M α β γ A) {a : Variants.C1.Event (Fin M)}

def full (n : ℕ) (x : Fin M) : Stage.Held β :=
  D1Correct.hold tr.lane (tr.step n).value.app.data x .all

def item (j : ℕ) :=
  (j,(Birth.lookup tr.flags j).map fun b ↦ (tr.lane (member M b)).1.pair.2)

def personal (n : ℕ) (x : Fin M) :=
  let g := (tr.base n).state.hist
  rows g.event (g.inbox x) x

private theorem full_eq (le : n ≤ Q) (x : Fin M) :
    full tr n x = ((personal tr n x).sort (· ≥ ·)).map (item tr) := by
  apply List.map_congr_left
  intro j hj
  have hj' := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj)).1
  obtain ⟨b,_,born,now⟩ := (tr.sound n le).old ((tr.base n).state.hist.sub x hj')
  rw [Trace.base] at now
  simp only [item,born,now]

theorem full_initial (x : Fin M) : full tr 0 x = [] := by
  rw [full_eq tr (Nat.zero_le Q),personal,Trace.base,tr.start]
  have empty : rows (History.empty tr.anchor).event ((History.empty tr.anchor).inbox x) x = ∅ :=
    Finset.eq_empty_of_forall_notMem fun _ h ↦ Finset.notMem_empty _ (Finset.mem_filter.mp h).1
  change ((rows (History.empty tr.anchor).event ((History.empty tr.anchor).inbox x) x).sort
    (· ≥ ·)).map _ = []
  simp [empty]

theorem full_posted (pub : tr.Posted q a) (x : Fin M) :
    full tr (q.val+1) x =
      if a.row = some x then
        ((tr.idx q).state.hist.rank,some (tr.lane (member M q)).1.pair.2)::full tr q.val x
      else full tr q.val x := by
  let g := (tr.idx q).state.hist
  have sub : rows g.event (g.inbox x) x ⊆ g.seen := (Finset.filter_subset _ _).trans (g.sub x)
  have first : item tr g.rank = (g.rank,some (tr.lane (member M q)).1.pair.2) := by
    rw [item,tr.birth pub]
    rfl
  rw [full_eq tr q.isLt,full_eq tr q.isLt.le,personal,personal,tr.ending,Trace.after,
    (Stage.Index.send q pub).1,← tr.old,History.publish_rows]
  split
  · rw [Finset.sort_insert (· ≥ ·) (fun _ h ↦ (g.before (sub h)).le)
      (fun h ↦ g.fresh (sub h))]
    exact congrArg (· :: _) first
  rfl

theorem full_pass (off : (tr.idx q).event (tr.cmd q) = none) (x : Fin M) :
    full tr (q.val+1) x = full tr q.val x := by
  rw [full_eq tr q.isLt,full_eq tr q.isLt.le,personal,personal,tr.ending,Trace.after,
    Stage.Index.history,← tr.old]
  unfold Stage.Index.event at off
  cases h : (tr.idx q).plan (tr.cmd q) with
  | publish _ => simp [h] at off
  | receive _ _ => simp only [Ledger.nextHist,History.receive_rows]
  | _ => rfl

theorem full_step (q : Fin Q) (x : Fin M) :
    full tr (q.val+1) x =
      if ((tr.idx q).event (tr.cmd q)).bind Event.row = some x then
        ((tr.idx q).state.hist.rank,some (tr.lane (member M q)).1.pair.2)::full tr q.val x
      else full tr q.val x := by
  cases hit : (tr.idx q).event (tr.cmd q) with
  | none => simpa using full_pass tr hit x
  | some a => exact full_posted tr hit x

def tick (k : ℕ) (q : Fin Q) (x : Fin M) (s : Book (Option β)) :=
  if ((tr.idx q).event (tr.cmd q)).bind Event.row = some x then
    record k s (tr.idx q).state.hist.rank (some (tr.lane (member M q)).1.pair.2)
  else s

def stream (k : ℕ) (x : Fin M) : ℕ → Book (Option β)
  | 0 => initial
  | n+1 => if h : n < Q then tick tr k ⟨n,h⟩ x (stream k x n) else stream k x n

theorem stream_step (k : ℕ) (q : Fin Q) (x : Fin M) :
    stream tr k x (q.val+1) = tick tr k q x (stream tr k x q.val) := by
  rw [stream,dite_eq_left q.isLt]

theorem stream_ok (k : ℕ) (le : n ≤ Q) (x : Fin M) :
    Ready k (stream tr k x n) (full tr n x) := by
  induction n with
  | zero =>
    rw [stream,full_initial]
    exact ready_initial _
  | succ n ih =>
    have ok := ih (Nat.le_of_succ_le le)
    let q : Fin Q := ⟨n,le⟩
    rw [stream_step tr k q,full_step tr q,tick]
    split
    · exact ok.record_ok _ _
    exact ok

theorem stream_support (k : ℕ) (le : n ≤ Q) (x : Fin M) (j : ℕ) :
    ((stream tr k x n).mark j).isSome ↔ j ∈ personal tr n x := by
  rw [(stream_ok tr k le x).support,full_eq tr le]
  simp [List.map_map,item,Function.comp_def]

theorem stream_count (k : ℕ) (le : n ≤ Q) (x : Fin M) :
    (stream tr k x n).ring.head.count = (personal tr n x).card := by
  simp [(stream_ok tr k le x).valid.length,full_eq tr le]

theorem stream_width (k : ℕ) (le : n ≤ Q) (x : Fin M) :
    (stream tr k x n).ring.head.width k = min (personal tr n x).card k := by
  rw [Header.width,stream_count tr k le]

theorem stream_history (le : n ≤ Q) (x : Fin M) :
    (personal tr n x).card ≤ n := by
  rw [←stream_count tr 0 le,(stream_ok tr 0 le x).valid.length]
  induction n with
  | zero => simp [full_initial]
  | succ n ih =>
    have b := ih (Nat.le_of_succ_le le)
    rw [full_step tr (⟨n,le⟩ : Fin Q)]
    split
    · exact Nat.succ_le_succ b
    exact Nat.le_succ_of_le b

theorem stream_snapshot (k : ℕ) (le : n ≤ Q) (x : Fin M) :
    snapshot k (stream tr k x n).ring =
      D1Correct.hold tr.lane (tr.step n).value.app.data x (.last k) := by
  rw [(stream_ok tr k le x).valid.snapshot_eq]
  simp only [full,D1Correct.hold,Retention.keep,List.map_take]

theorem stream_held (le : n ≤ Q) (x : Fin M) :
    snapshot tr.k (stream tr tr.k x n).ring = Recover.heldAt tr n x := by
  rw [stream_snapshot tr tr.k le]
  rfl

theorem update_held (q : Fin Q) (x : Fin M) :
    let s := stream tr tr.k x q.val
    snapshot tr.k (tick tr tr.k q x s).ring =
      if ((tr.idx q).event (tr.cmd q)).bind Event.row = some x then
        (Retention.last tr.k).registerKey (snapshot tr.k s.ring)
          ((tr.idx q).state.hist.rank,some (tr.lane (member M q)).1.pair.2)
      else snapshot tr.k s.ring := by
  dsimp only
  rw [←stream_step,stream_held tr q.isLt,stream_held tr q.isLt.le,Recover.held_step]

theorem stream_expose {x : Fin M} (expose : (tr.idx q).plan (tr.cmd q) = .expose x) :
    let s := stream tr tr.k x q.val
    let xs := contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q)
    snapshot tr.k s.ring = xs ∧ Exported tr.k s.ring 0 xs (2*xs.length) := by
  dsimp only
  rw [Recover.expose_held tr expose,←stream_held tr q.isLt.le]
  exact ⟨rfl,(stream_ok tr tr.k q.isLt.le x).valid.snapshot_cost⟩

theorem mark_entry {x : Fin M}
    (mine : ((tr.idx q).event (tr.cmd q)).bind Event.row = some x) (k : ℕ) :
    (stream tr k x (q.val+1)).mark (tr.idx q).state.hist.rank =
      some (ticket (stream tr k x q.val).ring) := by
  rw [stream_step,tick,ite_eq_left mine]
  exact Function.update_self _ _ _

theorem untouched {x : Fin M}
    (skip : ((tr.idx q).event (tr.cmd q)).bind Event.row ≠ some x) (k : ℕ) :
    stream tr k x (q.val+1) = stream tr k x q.val := by
  rw [stream_step,tick,ite_eq_right skip]

theorem register_actual {x : Fin M}
    (mine : ((tr.idx q).event (tr.cmd q)).bind Event.row = some x) (k : ℕ) :
    let s := stream tr k x q.val
    let t := stream tr k x (q.val+1)
    let j := (tr.idx q).state.hist.rank
    Runs k (register k (j,some (tr.lane (member M q)).1.pair.2)) s.ring t.ring ()
      1 (if k = 0 then 1 else if k ≤ s.ring.head.count then 3 else 2) ∧
      t.mark = Function.update s.mark j (some (ticket s.ring)) := by
  dsimp only
  rw [stream_step,tick,ite_eq_left mine]
  exact (stream_ok tr k q.isLt.le x).record_cost _ _

theorem mark_next {x : Fin M} {u : Pointer}
    (hit : (stream tr k x q.val).mark j = some u) :
    (stream tr k x (q.val+1)).mark j = some u := by
  have hj := (stream_support tr k q.isLt.le x j).mp (by simp [hit])
  rw [personal,←tr.old] at hj
  have ne := ((tr.idx q).state.hist.before
    ((tr.idx q).state.hist.sub x (Finset.mem_filter.mp hj).1)).ne
  rw [stream_step,tick]
  split
  · simp [record,ne,hit]
  exact hit

theorem mark_stable {x : Fin M} {u : Pointer} {b : ℕ}
    (hit : (stream tr k x b).mark j = some u) (lo : b ≤ n) (le : n ≤ Q) :
    (stream tr k x n).mark j = some u := by
  induction n,lo using Nat.le_induction with
  | base => exact hit
  | succ n _ ih => exact mark_next tr (q := ⟨n,le⟩) (ih (Nat.le_of_succ_le le))

end BeeKEMVariants.Dynamic.D1Ring
