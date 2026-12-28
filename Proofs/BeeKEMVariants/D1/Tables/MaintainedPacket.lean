module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedServe

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName HistoryPull.Named
open D1Wire.Meta (token archiveHeaders papers pool)

theorem chronicle_append (st : Ledger.State (Fin M)) (init : Metadata M)
    (rs tail : List (Request (Fin M))) :
    chronicle st init (rs ++ tail) =
      chronicle (Ledger.run st rs) (chronicle st init rs) tail := by
  induction rs generalizing st init with
  | nil => rfl
  | cons r rs ih => exact ih (Ledger.step st r) (record st r init)

theorem metadata_step (init : Metadata M) (b : Fin Q) :
    metadata tr init (b.val+1) = match tr.cmd b with
      | .inl _ => metadata tr init b.val
      | .inr r => record (tr.idx b).state r (metadata tr init b.val) := by
  rw [metadata,Home.requests_step,chronicle_append,Home.ledger_eq tr _ b.isLt.le,← tr.old]
  cases tr.cmd b <;> rfl

theorem issue_meta (init : Metadata M) {l : Local M} (current : Exact tr l φ q.val)
    (hit : (tr.idx q).plan (tr.cmd q) = .publish e) :
    let st := (tr.idx q).state
    let item := (l.sites e.author).make e (φ e.author st.hist.rank)
    metadata tr init (q.val+1) = HistoryPull.Named.issue (metadata tr init q.val)
      (e.author,st.count e.author+1) (HistoryPull.Named.stamp item) := by
  obtain ⟨r,cmd,sent⟩ := Home.actual_publish tr hit
  have z := current.before tr e.author
  rw [metadata_step,cmd]
  dsimp only
  rw [record,sent,z.make]
  rfl

theorem quiet_meta (init : Metadata M) (b : Fin Q)
    (off : ∀ a, (tr.idx b).plan (tr.cmd b) ≠ .publish a) :
    metadata tr init (b.val+1) = metadata tr init b.val := by
  rw [metadata_step]
  cases cmd : tr.cmd b with
  | inl _ => rfl
  | inr r =>
    rw [cmd,Stage.Index.plan] at off
    dsimp only [record]
    cases h : Ledger.plan (tr.idx b).state r with
    | publish a => exact (off a h).elim
    | _ => rfl

theorem ordinary_input (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) :
    stream tr q =
      .deliver x [singleInput tr q (untouched tr.anchor) (names M) x i] := by
  rw [stream,traffic,hit]
  unfold Home.Ordinary at full
  simp only [select,full,decide_true,ite_true]

theorem delayed_input (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (lag : ¬ Home.Ordinary tr q x i) :
    stream tr q = .deliver x (restored tr q (remote tr q) (untouched tr.anchor) (names M) x i) := by
  rw [stream,traffic,hit]
  unfold Home.Ordinary at lag
  simp only [select,lag,decide_false,Bool.false_eq_true,ite_false]

theorem issue_input (hit : (tr.idx q).plan (tr.cmd q) = .publish e) :
    stream tr q = .publish e (handles tr (names M) e.author (tr.idx q).state.hist.rank) := by
  rw [stream,traffic,hit]
  dsimp only
  rw [sender_slot tr hit (names M)]

end BeeKEMVariants.Dynamic.Maintained
