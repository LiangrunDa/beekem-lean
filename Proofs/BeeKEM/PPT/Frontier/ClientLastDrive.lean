module

public import Proofs.BeeKEM.PPT.Frontier.ClientView

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientLast

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement ClientView
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Observe.Windows.Only (policy)
open TreeStack (size_pair size_unary)

def config (M Q k : Nat) : Word :=
  pair (unaryWord M) (pair (unaryWord Q) (unaryWord k))

def pack (cfg : Word) (leftover : Nat) (replay state : Word) : Word :=
  pair cfg (pair (unaryWord leftover) (pair replay state))

def setup (m q : Nat → Nat) (x : Word) : Word :=
  let z := qWho x
  let k := qTag x
  config (m z) (q z) (clipped q z k)

variable (B : Builder)

def test (cfg replay req : Word) : Bool :=
  let M := qTag cfg
  let Q := qWho cfg
  let k := (right (right cfg)).length
  checkShadow Q k (shadowStep B M Q replay req)

def drive (m q : Nat → Nat) (a : Driver) : Driver where
  boot x :=
    let cfg := setup m q x
    pack cfg (qWho cfg+1) (pair absent []) (a.boot (right x))
  move x :=
    let action := a.move (qSeen x)
    if qWho x = 0 then action
    else if action.1 then action
    else if test B (left x) (ctr x) action.2.2 then action else (true,false,[])
  resume x :=
    let cfg := left x.1
    let state := qSeen x.1
    let req := (a.move state).2.2
    let next := shadowStep B (qTag cfg) (qWho cfg) (ctr x.1) req
    pack cfg (qWho x.1 - 1) next (a.resume (state,x.2))

@[fun_prop] theorem pack_time {cfg replay state : A → Word} {d : A → Nat}
    (hc : ComputableInPolyTime cfg enc encBits) (hd : ComputableInPolyTime d enc encUnary)
    (hv : ComputableInPolyTime replay enc encBits) (hs : ComputableInPolyTime state enc encBits) :
    ComputableInPolyTime (fun a ↦ pack (cfg a) (d a) (replay a) (state a)) enc encBits :=
  pair_time hc (pair_time (unaryWord_time hd) (pair_time hv hs))

theorem setup_time (p : Inputs S W m q r) : ComputableInPolyTime (setup m q) encBits encBits := by
  have x := ComputableInPolyTime.id' (encIn := encBits)
  have z := Inspect.qWho_time x
  have k := Inspect.qTag_time x
  have M := p.size.members.comp z
  have Q := p.size.queries.comp z
  have lim := unary_min.comp (k.prod (unary_add' Q (.const 2)))
  exact pair_time (unaryWord_time M) (pair_time (unaryWord_time Q) (unaryWord_time lim))

@[fun_prop] theorem test_time {cfg replay req : A → Word}
    (hc : ComputableInPolyTime cfg enc encBits) (hv : ComputableInPolyTime replay enc encBits)
    (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ test B (cfg a) (replay a) (req a)) enc encBool :=
  checkShadow_time (Inspect.qWho_time hc) (length_bits.comp (right_time (right_time hc)))
    (shadowStep_time B (Inspect.qTag_time hc) (Inspect.qWho_time hc) hv hr)

theorem drive_time (p : Inputs S W m q r) {a : Driver} (time : a.Time) :
    (drive B m q a).Time where
  boot := pack_time (setup_time p) (unary_add' (Inspect.qWho_time (setup_time p)) (.const 1))
    (.const (pair absent [])) (time.boot.comp (right_time id'))
  move := by
    have x := ComputableInPolyTime.id' (encIn := encBits)
    have action := time.move.comp (Inspect.qSeen_time x)
    have free := (Inspect.qWho_time x).decide_eq' (.const 0)
    have ok := test_time B (left_time x) (ctr_time x) action.snd'.snd'
    exact free.ite_decide action (action.fst'.ite action (ok.ite action (.const (true,false,[]))))
  resume := by
    have x := ComputableInPolyTime.fst encBits encBits
    have y := ComputableInPolyTime.snd encBits encBits
    have cfg := left_time x
    have state := Inspect.qSeen_time x
    have req := (time.move.comp state).snd'.snd'
    have next := shadowStep_time B (Inspect.qTag_time cfg) (Inspect.qWho_time cfg) (ctr_time x) req
    exact pack_time cfg (unary_sub' (Inspect.qWho_time x) (.const 1)) next
      (time.resume.comp (state.prod y))

abbrev Board (M : Nat) (τ : Type) := Monitor.Policy.State (Observe.State (User M)) τ

variable {R τ : Type} {k : Nat} {C : Actor (User M) R τ} {s : Board M τ}

def guard (Q k : Nat) (C : Actor (User M) R τ) : Actor (User M) R (Board M τ) :=
  (policy M k).code false C (Q+1)

theorem sent (lt : 0 < s.1) {req : Request (User M)}
    (go : ((guard Q k C).move s).value = .inr req) :
    (C.move s.2.2).value = .inr req :=
  ((policy M k (R := R)).sent false (a := (C.move s.2.2).value) (x := s.2.1) lt go).1

theorem next (Q k : Nat) {req : Request (User M)}
    (go : (C.move s.2.2).value = .inr req) (y : R) :
    ((guard Q k C).resume s y).value =
      (s.1-1,(Observe.step s.2.1 req).value,(C.resume s.2.2 y).value) := by
  simp only [guard, Monitor.Policy.code, go]
  rfl

theorem test_value (k : Nat) (v : Observe.State (User M)) (req : Request (User M))
    (ok : Clean Q i v) (lt : i < Q+1) :
    test B (config M Q k) (shadow Q v) (requestCode req) =
      ((policy M k (R := R)).allow v req).value := by
  have rank := ok.kept.rank.trans_lt (Nat.succ_lt_succ lt)
  simp only [test, config, qTag, qWho, left_pair, right_pair, unaryWord_length,
    shadowStep_value B Q _ rank, checkShadow_value k _ (ok.step lt req) lt]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientLast
