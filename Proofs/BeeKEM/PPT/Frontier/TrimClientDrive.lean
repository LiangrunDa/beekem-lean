module

public import Proofs.BeeKEM.PPT.Frontier.TrimClientSize

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement Levels.Family ClientView
open Inspect (qTag qWho qTarget qSeen)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z : Nat} {A : Type} {enc : A ↪ Word}

abbrev Index := (Nat × Nat) × (Nat × Nat)

abbrev Code := Index × Word → Nat

abbrev indexEncoding := encProd (encProd encUnary encUnary) (encProd encUnary encUnary)

def Fast (f : Code) : Prop :=
  ComputableInPolyTime f (encProd indexEncoding encBits) encUnary

def Matches (f : Code) (z k : Nat) (tape : Word) (p : Veil.Plan (User M)) : Prop :=
  ∀ d (x : User M), f (((z,k),(d,x.val)),tape) = (p d x).value

def info (z k d : Nat) (tape : Word) :=
  pair (unaryWord z) (pair (unaryWord k) (pair (unaryWord d) tape))

def nextInfo (w : Word) := info (qTag w) (qWho w) (qTarget w + 1) (qSeen w)

def limit (f : Code) (w req : Word) :=
  f (((qTag w, qWho w),(qTarget w, qWho req)),qSeen w)

section

variable {z k d : A → Nat} {tape w req : A → Word} {f : Code}

@[fun_prop] theorem info_time (hz : ComputableInPolyTime z enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime (fun a ↦ info (z a) (k a) (d a) (tape a)) enc encBits :=
  pair_time (unaryWord_time hz) (pair_time (unaryWord_time hk) (pair_time (unaryWord_time hd) ht))

@[fun_prop] theorem nextInfo_time (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a ↦ nextInfo (w a)) enc encBits :=
  info_time (Inspect.qTag_time hw) (Inspect.qWho_time hw)
    (unary_add' (Inspect.qTarget_time hw) (.const 1)) (Inspect.qSeen_time hw)

theorem limit_time (fast : Fast f) (hw : ComputableInPolyTime w enc encBits)
    (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ limit f (w a) (req a)) enc encUnary := by
  unfold Fast at fast
  have ctx := (Inspect.qTag_time hw).prod (Inspect.qWho_time hw)
  have input := (Inspect.qTarget_time hw).prod (Inspect.qWho_time hr)
  exact fast.comp ((ctx.prod input).prod (Inspect.qSeen_time hw))

end

theorem nextInfo_value (z k d : Nat) (tape : Word) :
    nextInfo (info z k d tape) = info z k (d+1) tape := by
  simp only [nextInfo, info, qTag, qWho, qTarget, qSeen, left_pair, right_pair, unaryWord_length]

theorem Matches.valid {f : Code} {k : Nat} {tape : Word} {p : Veil.Plan (User M)}
    (ok : Matches f z k tape p) (d : Nat) (req : Request (User M)) :
    Valid p d (limit f (info z k d tape) (requestCode req)) req := by
  intro x eq
  subst req
  simp only [limit, info, requestCode, qTag, qWho, qTarget, qSeen, left_pair, right_pair,
    unaryWord_length, size_unary, ok d x]

def program (S : Setup P bits) (m q : Nat → Nat) (f : Code) (a : Driver) : Driver where
  boot x :=
    let w := info (qWho x) (qTag x) 0 (ctr x)
    let init := pack (settings S m q x) absent (pair absent []) (qSeen (right x)) absent (a.boot x)
    pair w init
  move x :=
    let w := left x
    let state := right x
    let action := a.move (right (right state))
    let cfg := left (left state)
    let replay := right (right (left state))
    if action.1 then
      (true, action.2.1 && checkShadow (qWho cfg) (qTarget cfg) replay, [])
    else (false, false, send (limit f w action.2.2) action.2.2)
  resume x :=
    let w := left x.1
    let st := right x.1
    let cfg := left (left st)
    let outer := left (right (left st))
    let replay := right (right (left st))
    let hello := left (left (right st))
    let inner := right (left (right st))
    let state := right (right st)
    let req := (a.move state).2.2
    let M := qTag cfg
    let Q := qWho cfg
    let v := limit f w req
    let y := reply (qSeen cfg) (qTarget cfg) hello outer inner v req x.2
    let out := updateCache treeBuilder M Q outer (send v req) x.2
    let log := shadowStep treeBuilder M Q replay req
    pair (nextInfo w) (pack cfg out log hello (update M Q inner v req x.2) (a.resume (state,y)))

theorem program_time (p : Inputs S W m q r) {f : Code} (fast : Fast f) {a : Driver}
    (time : a.Time) : (program S m q f a).Time where
  boot := by
    have x := ComputableInPolyTime.id' (encIn := encBits)
    have w := info_time (Inspect.qWho_time x) (Inspect.qTag_time x) (.const 0) (ctr_time x)
    exact pair_time w (pack_time (settings_time p) (.const absent) (.const (pair absent []))
      (Inspect.qSeen_time (right_time x)) (.const absent) time.boot)
  move := by
    have x := ComputableInPolyTime.id' (encIn := encBits)
    have st := right_time x
    have action := time.move.comp (right_time (right_time st))
    have cfg := left_time (left_time st)
    have log := right_time (right_time (left_time st))
    have test := checkShadow_time (Inspect.qWho_time cfg) (Inspect.qTarget_time cfg) log
    have stop := (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true).prod
      ((bool_and' action.snd'.fst' test).prod (.const (encOut := encBits) []))
    have req := action.snd'.snd'
    have v := limit_time fast (left_time x) req
    exact action.fst'.ite stop ((ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod (send_time v req)))
  resume := by
    have x := ComputableInPolyTime.fst encBits encBits
    have y := ComputableInPolyTime.snd encBits encBits
    have w := left_time x
    have st := right_time x
    have cfg := left_time (left_time st)
    have outer := left_time (right_time (left_time st))
    have log := right_time (right_time (left_time st))
    have hello := left_time (left_time (right_time st))
    have inner := right_time (left_time (right_time st))
    have state := right_time (right_time st)
    have req := (time.move.comp state).snd'.snd'
    have M := Inspect.qTag_time cfg
    have Q := Inspect.qWho_time cfg
    have v := limit_time fast w req
    have ans := reply_time (Inspect.qSeen_time cfg) (Inspect.qTarget_time cfg)
      hello outer inner v req y
    have out := updateCache_time treeBuilder M Q outer (send_time v req) y
    have next := shadowStep_time treeBuilder M Q log req
    exact pair_time (nextInfo_time w) (pack_time cfg out next hello (update_time M Q inner v req y)
      (time.resume.comp (state.prod ans)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient
