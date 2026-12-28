module

public import Proofs.BeeKEM.PPT.Frontier.InspectSingle
public import Proofs.BeeKEM.PPT.Mirror
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning (Replayed)
open Live.Phase.Learning.Journey (finish)
open IdealSecret (Bits)

section Trace

variable {D : Suite} {Ω : Type} {n h : Nat}

private def trace (st : Pack.Syntax.State (User M)) :
    List (Request (User M)) → Transcript (User M)
  | [] => ⟨Pack.Syntax.dag st,[],false,false⟩
  | req :: rs =>
    let a := Pack.Syntax.step st req
    (trace a.state rs).record req a

private theorem trace_value (I : Public.Inputs (User M) D) (k : Nat)
    (out : Public.Root (User M) D → Bits n) (w : Nat → Bool) (y : Nat → Bits n)
    (st : Public.State (User M) D) (j : Nat) (rs : List (Request (User M))) :
    finish I k out w y st j (Pack.Syntax.linear false rs) = trace (Pack.Syntax.state st) rs := by
  induction rs generalizing st j with
  | nil => simp only [Pack.Syntax.linear, finish, trace, Pack.Syntax.dag_project]
  | cons req rs ih =>
    simp only [Pack.Syntax.linear, finish, trace, ih, Pack.Syntax.next I k,
      Pack.Syntax.actual_record I k]

private def Future (st : Public.State (User M) D) (log : List (Query (User M))) : Prop :=
  ∀ (rs : List (Request (User M))) (guess win : Bool),
    let rest := trace (Pack.Syntax.state st) rs
    Replayed ⟨rest.dag,log ++ rest.log,guess,win⟩

private theorem start_future (D₀ : Data (User M) Ω D n) (x : Ω)
    (y : Nat → Bits n) : Future ((none,∅) : Public.State (User M) D) [] := by
  intro rs guess win
  have ok := Replayed.derived D₀ Data.unchanged (fun _ ↦ Pack.Syntax.linear false rs)
    1 (fun _ ↦ false) x y
  rw [Phase.Learning.Journey.derived, trace_value] at ok
  exact ⟨⟨ok.serial,ok.positive,ok.prior,ok.cold⟩,ok.decoded⟩

private theorem future_call {st : Public.State (User M) D} {log : List (Query (User M))}
    (ok : Future st log) (R : Mask M Q) (hh : 0 < h) (fill : D.SK) (bk : Select.Book D)
    (C : Wide.Meter.Cache D M Q h) (limit : Nat) (t : Nat → Bits n)
    (value : Public.Root (User M) D → Bits n) (k : Nat) (req : Request (User M)) :
    let a := hostCall (Guarded.session R hh fill bk C limit t value) k st req
    Future a.state (log ++ [req.record a]) := by
  let I := Select.Meter.input R fill bk C hh
  let a := hostCall (Guarded.session R hh fill bk C limit t value) k st req
  have next : (Pack.Syntax.step (Pack.Syntax.state st) req).state = Pack.Syntax.state a.state := by
    simp only [a, hostCall, Guarded.session, Select.Meter.step_value R fill bk C hh k limit t value]
    exact Pack.Syntax.next I k req st
  have same : req.record (Pack.Syntax.step (Pack.Syntax.state st) req) = req.record a := by
    rw [Pack.Syntax.record I k]
    simp only [a, hostCall, Guarded.session, Select.Meter.step_value R fill bk C hh k limit t value]
    cases req <;> rfl
  intro _ rs guess win
  have init := ok (req :: rs) guess win
  simp only [trace, Transcript.record, next, same] at init
  simpa only [List.append_assoc, List.singleton_append] using init

end Trace

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits}
    {t : Ticket m q r L} {f : MapKey (P t.z) (bits t.z)}
    {v : t.Scene P bits} {R : Mask (m t.z) (q t.z)}
    {st : Public.State (User (m t.z)) (P t.z)} {i : Nat}
    {log : List (Query (User (m t.z)))} {win : Bool}

theorem reached_replayed (h : t.reached S f v R st i log win) (guess : Bool) :
    Replayed ⟨Public.graph st,log,guess,win⟩ := by
  have ok : Future st log := by
    unfold Ticket.reached at h
    induction h with
    | start =>
      exact start_future (Wide.generate (m t.z) (q t.z) _ (Varying.positive q t.z)
        (S.K t.z) (S.e t.z)) v.side.1.1.1 (fun _ ↦ S.pad t.z)
    | after _ req ih =>
      unfold Ticket.trialGame Guarded.game
      exact future_call ih _ _ _ _ _ _ _ _ _ req
  simpa only [trace,Pack.Syntax.dag_project,List.append_nil] using ok [] guess win

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
