module

public import Proofs.BeeKEM.PPT.Frontier.ClientMask
public import Proofs.BeeKEM.PPT.Frontier.InspectPass
public import Proofs.BeeKEM.PPT.Frontier.WrapRead

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def effective (q : Nat → Nat) (z k : Nat) := (window q (clipped q z k)).win z

def header (S : Setup P bits) (m q : Nat → Nat) (z k : Nat) : Word :=
  pair (unaryWord (m z)) (pair (unaryWord (q z))
    (pair (unaryWord (effective q z k)) (message S z (S.fill z))))

def settings (S : Setup P bits) (m q : Nat → Nat) (x : Word) : Word :=
  header S m q (qWho x) (qTag x)

theorem settings_time (p : Inputs S W m q r) :
    ComputableInPolyTime (settings S m q) encBits encBits := by
  have self := ComputableInPolyTime.id' (encIn := encBits)
  have z := Inspect.qWho_time self
  have k := Inspect.qTag_time self
  have m := p.size.members.comp z
  have q := p.size.queries.comp z
  have cap := unary_add' q (.const 2)
  have cut := unary_min.comp (k.prod cap)
  have win := unary_min.comp ((unary_max.comp ((ComputableInPolyTime.const 1).prod cut)).prod cap)
  have fill := (pad_time p.size p.good).comp z
  exact pair_time (unaryWord_time m) (pair_time (unaryWord_time q)
    (pair_time (unaryWord_time win) fill))

def checkShadow (Q k : Nat) (state : Word) : Bool :=
  let st := left state
  let dg := if hasEvent st then edges (right st) else repeatTab (Q+2) (viewCode ∅)
  Inspect.predicate dg (right state) k

@[fun_prop] theorem checkShadow_time {q k : A → Nat} {st : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun a ↦ checkShadow (q a) (k a) (st a)) enc encBool := by
  have s := left_time hs
  have dg := (hasEvent_time s).ite (edges_time (right_time s))
    (repeatTab_time (unary_add' hq (.const 2)) (.const (viewCode ∅)))
  exact Inspect.predicate_time dg (right_time hs) hk

theorem checkShadow_value (k : Nat) (v : Observe.State (User M)) (ok : Clean Q i v)
    (le : i ≤ Q+1) :
    checkShadow Q k (shadow Q v) = (Cost.check v.dag k v.log).value := by
  have dg : (if hasEvent (publicCache unitWire 0 Q v.s)
      then edges (right (publicCache unitWire 0 Q v.s)) else repeatTab (Q+2) (viewCode ∅)) =
      dagCode Q v.dag := by
    simp only [publicCache, hasEvent_code, Observe.State.dag]
    cases v.s with
    | none => rfl
    | some g =>
      simp only [Option.isSome_some, ite_true, maybeCode, present, right_pair, edges_value]
      rfl
  have past : DagBound Q v.dag := ok.kept.dag le
  simp only [checkShadow, shadow, right_pair, left_pair, dg]
  exact Bool.eq_iff_iff.mpr ((Inspect.predicate_iff past v.log k).trans
    (Cost.check_iff v.dag k v.log).symm)

def pack (cfg outer replay hello inner state : Word) : Word :=
  pair (pair cfg (pair outer replay)) (pair (pair hello inner) state)

@[fun_prop] theorem pack_time {cfg outer replay hello inner state : A → Word}
    (hc : ComputableInPolyTime cfg enc encBits) (ho : ComputableInPolyTime outer enc encBits)
    (hv : ComputableInPolyTime replay enc encBits) (hh : ComputableInPolyTime hello enc encBits)
    (hi : ComputableInPolyTime inner enc encBits) (hs : ComputableInPolyTime state enc encBits) :
    ComputableInPolyTime (fun a ↦ pack (cfg a) (outer a) (replay a) (hello a) (inner a) (state a))
      enc encBits :=
  pair_time (pair_time hc (pair_time ho hv)) (pair_time (pair_time hh hi) hs)

variable (B : Builder)

def drive (S : Setup P bits) (m q : Nat → Nat) (a : Driver) : Driver where
  boot x :=
    let y := right x
    pack (settings S m q x) absent (pair absent []) (qSeen y) absent (a.boot y)
  move x :=
    let action := a.move (right (right x))
    let cfg := left (left x)
    let replay := right (right (left x))
    if action.1 then
      (true, action.2.1 && checkShadow (qWho cfg) (qTarget cfg) replay, [])
    else (false, false, reroute action.2.2)
  resume x :=
    let cfg := left (left x.1)
    let outer := left (right (left x.1))
    let replay := right (right (left x.1))
    let hello := left (left (right x.1))
    let inner := right (left (right x.1))
    let state := right (right x.1)
    let req := (a.move state).2.2
    let M := qTag cfg
    let Q := qWho cfg
    let y := toUser B (qSeen cfg) (qTarget cfg) hello outer inner req x.2
    pack cfg (updateCache B M Q outer (reroute req) x.2) (shadowStep B M Q replay req)
      hello (keepInner B M Q inner req x.2) (a.resume (state,y))

theorem drive_time (p : Inputs S W m q r) {a : Driver} (time : a.Time) :
    (drive B S m q a).Time where
  boot := by
    have input := right_time (ComputableInPolyTime.id' (encIn := encBits))
    exact pack_time (settings_time p) (.const absent) (.const (pair absent []))
      (Inspect.qSeen_time input) (.const absent) (time.boot.comp input)
  move := by
    have x := ComputableInPolyTime.id' (encIn := encBits)
    have action := time.move.comp (right_time (right_time x))
    have cfg := left_time (left_time x)
    have log := right_time (right_time (left_time x))
    have test := checkShadow_time (Inspect.qWho_time cfg) (Inspect.qTarget_time cfg) log
    have stop := (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true).prod
      ((bool_and' action.snd'.fst' test).prod (.const (encOut := encBits) []))
    exact action.fst'.ite stop ((ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod (reroute_time action.snd'.snd')))
  resume := by
    have x := ComputableInPolyTime.fst encBits encBits
    have reply := ComputableInPolyTime.snd encBits encBits
    have cfg := left_time (left_time x)
    have outer := left_time (right_time (left_time x))
    have log := right_time (right_time (left_time x))
    have hello := left_time (left_time (right_time x))
    have inner := right_time (left_time (right_time x))
    have state := right_time (right_time x)
    have req := (time.move.comp state).snd'.snd'
    have M := Inspect.qTag_time cfg
    have Q := Inspect.qWho_time cfg
    have y := toUser_time B (Inspect.qSeen_time cfg) (Inspect.qTarget_time cfg)
      hello outer inner req reply
    exact pack_time cfg (updateCache_time B M Q outer (reroute_time req) reply)
      (shadowStep_time B M Q log req) hello (keepInner_time B M Q inner req reply)
      (time.resume.comp (state.prod y))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView
