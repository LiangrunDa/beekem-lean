module

public import Proofs.BeeKEM.PPT.Frontier.EndClientBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.EndClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z k : Nat} {A : Type} {enc : A ↪ Word} {F : Code}

open ClientView
open Inspect (qTag qWho qSeen)

def report (Q : Nat) (replay : Word) (b : Bool) : Word :=
  let st := left replay
  let dg := if hasEvent st then edges (right st) else repeatTab (Q+2) (viewCode ∅)
  pair dg (pair (right replay) (if b then [true,false] else [false,false]))

@[fun_prop] theorem report_time {q : A → Nat} {v : A → Word} {b : A → Bool}
    (hq : ComputableInPolyTime q enc encUnary) (hv : ComputableInPolyTime v enc encBits)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a ↦ report (q a) (v a) (b a)) enc encBits := by
  have st := left_time hv
  have dg := (hasEvent_time st).ite (edges_time (right_time st))
    (repeatTab_time (unary_add' hq (.const 2)) (.const (viewCode ∅)))
  exact pair_time dg (pair_time (right_time hv) (hb.ite (.const [true,false]) (.const [false,false])))

theorem report_value (Q : Nat) (v : Observe.State (User M)) (b : Bool) :
    report Q (shadow Q v) b = reportCode Q (EndFilter.snapshot v b) := by
  have dg : (if hasEvent (publicCache unitWire 0 Q v.s)
      then edges (right (publicCache unitWire 0 Q v.s)) else repeatTab (Q+2) (viewCode ∅)) =
      dagCode Q v.dag := by
    simp only [publicCache, hasEvent_code, Observe.State.dag]
    cases v.s with
    | none => rfl
    | some g =>
      simp only [Option.isSome_some, ite_true, maybeCode, present, right_pair, edges_value]
      rfl
  simp only [report, shadow, right_pair, left_pair, dg]
  cases b <;> rfl

def drive (m q : Nat → Nat) (F : Code) (a : Driver) : Driver where
  boot x :=
    ClientLast.pack (ClientLast.setup m q x) (qWho x) (pair absent []) (a.boot (right x))
  move x :=
    let cfg := left x
    let action := a.move (qSeen x)
    if action.1 then
      let t := report (qWho cfg) (ctr x) action.2.1
      (true, action.2.1 && F ((qWho x,(right (right cfg)).length),t), [])
    else action
  resume x :=
    let cfg := left x.1
    let state := qSeen x.1
    let req := (a.move state).2.2
    let next := shadowStep treeBuilder (qTag cfg) (qWho cfg) (ctr x.1) req
    ClientLast.pack cfg (qWho x.1) next (a.resume (state,x.2))

theorem drive_time (p : Inputs S W m q r) (fast : Fast F) {a : Driver} (time : a.Time) :
    (drive m q F a).Time where
  boot := ClientLast.pack_time (ClientLast.setup_time p) (Inspect.qWho_time id')
    (.const (pair absent [])) (time.boot.comp (right_time id'))
  move := by
    unfold Fast at fast
    have x := ComputableInPolyTime.id' (encIn := encBits)
    have cfg := left_time x
    have action := time.move.comp (Inspect.qSeen_time x)
    have t := report_time (Inspect.qWho_time cfg) (ctr_time x) action.snd'.fst'
    have width := length_bits.comp (right_time (right_time cfg))
    have verdict := fast.comp (((Inspect.qWho_time x).prod width).prod t)
    have stop := (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true).prod
      ((bool_and' action.snd'.fst' verdict).prod (.const (encOut := encBits) []))
    exact action.fst'.ite stop action
  resume := by
    have x := ComputableInPolyTime.fst encBits encBits
    have y := ComputableInPolyTime.snd encBits encBits
    have cfg := left_time x
    have state := Inspect.qSeen_time x
    have req := (time.move.comp state).snd'.snd'
    have next := shadowStep_time treeBuilder (Inspect.qTag_time cfg) (Inspect.qWho_time cfg)
      (ctr_time x) req
    exact ClientLast.pack_time cfg (Inspect.qWho_time x) next (time.resume.comp (state.prod y))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.EndClient
