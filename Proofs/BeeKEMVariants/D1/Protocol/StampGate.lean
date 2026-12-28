module

public import Proofs.BeeKEMVariants.D1.Protocol.StampRoute
public import Proofs.BeeKEMVariants.D1.History.PaidTrace

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Stamp

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

open D1Paid

def mark (q : Fin Q) (x : Fin M) (name : Head.LocalName.Name (Fin M)) :=
  done (received (tr.base q.val).state x) name

theorem mark_eq (src : Home.Origin tr q.val i b r e) (x : Fin M) :
    mark tr q x (fields tr b e).name = decide (i ∈ (tr.idx q).state.hist.inbox x) := by
  have ok := (tr.sound q.val q.isLt.le).valid
  obtain ⟨hi,name⟩ := (Head.LocalName.address_iff ok).mp src.index
  change Head.LocalName.address _ i = (fields tr b e).name at name
  rw [tr.old,mark,← name,Bool.eq_iff_iff,done_iff ok hi,decide_eq_true_eq]

variable {xs : List (D1Wire.Meta.Item M)} {db : Head.LocalName.Cache (Fin M)}

def flagsOn (q : Fin Q) (x : Fin M) (xs : List (D1Wire.Meta.Item M))
    (db : Head.LocalName.Cache (Fin M)) (h : Head.LocalName.Header (Fin M)) :=
  let st := (tr.base q.val).state
  inspect db (received st x) (localRecords st x xs) xs (.real h)

theorem predecessor (src : Home.Origin tr q.val i b r e)
    (path : Head.LocalName.Path (D1Wire.Meta.pool tr q.val) (fun _ ↦ none) xs db)
    {f : Flags} (found : flagsOn tr q x xs db (D1Wire.Meta.causal tr b e) = some f) :
    f.predecessor = true ↔ Home.Ordinary tr q x i := by
  have pub : tr.Posted b e := Index.event_iff.mpr src.actual
  have h := issued_flags tr pub src.before q.isLt.le path x
  dsimp only at h
  rw [flagsOn,h] at found
  split at found
  · simp only [← Option.some.inj found,checks,Home.Ordinary,tr.old,src.rank,decide_eq_true_eq]
  contradiction

theorem by_name (src : Home.Origin tr q.val i b r e)
    (cmd : tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x))
    (path : Head.LocalName.Path (D1Wire.Meta.pool tr q.val) (fun _ ↦ none) xs db)
    {f : Flags} (found : flagsOn tr q x xs db (D1Wire.Meta.causal tr b e) = some f)
    (hot : f.predecessor = true) :
    Receiver tr q x i (fields tr b e) (mark tr q x (fields tr b e).name) :=
  receiver tr src cmd ((predecessor tr src path found).mp hot) (mark_eq tr src x)

theorem prior (pub : tr.Posted b e) (lt : b.val < q.val) :
    ∃ u, Home.Origin tr q.val (tr.idx b).state.hist.rank b u e := by
  have hit := Index.event_iff.mp pub
  obtain ⟨u,cmd,_⟩ := Home.actual_publish tr hit
  obtain ⟨idx,pkt⟩ := Home.sent tr hit lt q.isLt.le
  obtain ⟨p,_,flag,tbl⟩ := (tr.sound q.val q.isLt.le).old (Ledger.index_sound idx).1
  have same := Option.some.inj (flag.symm.trans (tr.birth pub))
  subst p
  exact ⟨u,lt,flag,tbl,cmd,hit,rfl,idx,pkt⟩

theorem ordinary (pub : tr.Posted b e) (lt : b.val < q.val)
    (cmd : tr.cmd q = .inr (.deliver (fields tr b e).name.1 (fields tr b e).name.2 x))
    (path : Head.LocalName.Path (D1Wire.Meta.pool tr q.val) (fun _ ↦ none) xs db)
    {f : Flags} (found : flagsOn tr q x xs db (D1Wire.Meta.causal tr b e) = some f)
    (hot : f.predecessor = true) :
    Receiver tr q x (tr.idx b).state.hist.rank (fields tr b e)
      (mark tr q x (fields tr b e).name) := by
  obtain ⟨u,src⟩ := prior tr pub lt
  exact by_name tr src cmd path found hot

end Proofs.BeeKEM.Variants.C1.Stamp
