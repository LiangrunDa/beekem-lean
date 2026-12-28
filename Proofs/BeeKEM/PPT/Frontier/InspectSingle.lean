module

public import Proofs.BeeKEM.PPT.Frontier.InspectReach
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q r L w : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {H : Book m q L w}

structure RowsCode (r : Nat → Nat) (H : Book m q L w) where
  start : (CellInput × Nat) × Nat → Bool
  decideRow : ((CellInput × Word) × Nat) × Nat → Bool
  startTime : ComputableInPolyTime start (encProd requestEncoding encUnary) encBool
  readTime : ComputableInPolyTime decideRow (encProd (encProd logEncoding encUnary) encUnary) encBool
  initial : ∀ (t : Ticket m q r L) (src : Word) (l : Fin (L t.z)) (x : User (m t.z)),
    start ((t.input src,l.val),x.val) = (t.rule H).initial l x
  read : ∀ (t : Ticket m q r L) (src : Word) (log : Transcript (User (m t.z))),
    DagBound (q t.z) log.dag → ∀ (l : Fin (L t.z)) (i : Wide.Slot (q t.z)),
    decideRow (((t.input src,reportCode (q t.z) log),l.val),i.val) =
      (t.rule H).read l i (Pack.throughRow i log.log)

namespace RowsCode

def inspector (rows : RowsCode r H) (sz : Sizes S m q r) (c : Bool) : Inspector where
  start := rows.start
  decideRow := rows.decideRow
  valid := valid m q
  pass := pass c
  startTime := rows.startTime
  readTime := rows.readTime
  fitTime := valid_time sz
  passTime := pass_time c

theorem audits (rows : RowsCode r H) (p : Inputs S W m q r) (c flex : Bool)
    (t : Ticket m q r L) (f : MapKey (P t.z) (bits t.z)) (v : t.Scene P bits) (src : Word) :
    t.Audits S f v ((historyHost W m q).format (channel S W m) q flex) src c
      (rows.inspector p.size c) H := by
  refine ⟨rows.initial t src,?_⟩
  intro R s i qs win reach le guess
  have h := reached_bound reach le
  let log : Transcript (User (m t.z)) := ⟨Public.graph s,qs,guess,win⟩
  exact ⟨rows.read t src log h,valid_iff t src log h,pass_iff t src log h c⟩

theorem rawAudit (rows : RowsCode r H) (p : Inputs S W m q r) (c : Bool) :
    RawAudit p (channel S W m) (historyHost W m q) (rows.inspector p.size c) H c :=
  fun t _ _ _ _ ↦ rows.audits p c false t _ _ _

theorem flexAudit (rows : RowsCode r H) (p : Inputs S W m q r) (c : Bool) :
    FlexAudit p (channel S W m) (historyHost W m q) (rows.inspector p.size c) H c :=
  fun t _ _ _ _ _ ↦ rows.audits p c true t _ _ _

end RowsCode

def single (m q r : Nat → Nat) : RowsCode r (singleRow m q) where
  start _ := true
  decideRow _ := true
  startTime := .const _
  readTime := .const _
  initial _ _ _ _ := rfl
  read t src log h l i := by
    symm
    unfold Ticket.rule
    simp only [Phase.Traffic.Guard.program]
    exact Phase.Traffic.Guard.subset_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem raw_single (p : Inputs S W m q r) (c : Bool) :
    RawAudit p (channel S W m) (historyHost W m q)
      ((single m q r).inspector p.size c) (singleRow m q) c :=
  (single m q r).rawAudit p c

theorem flex_single (p : Inputs S W m q r) (c : Bool) :
    FlexAudit p (channel S W m) (historyHost W m q)
      ((single m q r).inspector p.size c) (singleRow m q) c :=
  (single m q r).flexAudit p c

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
