module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientLink

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open TreeStack (size_pair size_unary)
open ClientView (ctr)
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def setup (bits m q r : Nat → Nat) (w : Word) :=
  split bits m q r (qWho w) (qTag w) (ctr w)

def pack (cfg : Word) (j : Nat) (st log body : Word) : Word :=
  pair cfg (pair (unaryWord j) (pair (pair st log) body))

def drive (bits m q r : Nat → Nat) (a : Driver) : Driver where
  boot x :=
    let d := setup bits m q r x
    let input := pair (left (right x)) (pair (left d) (qSeen x))
    pack (right d) 0 absent [] (a.boot input)
  move x :=
    let c := left x
    let cfg := left c
    let cmd := a.move (qSeen x)
    if cmd.1 then
      let ok := ClientView.checkShadow (qWho cfg) (right (right cfg)).length (ctr x)
      (true, cmd.2.1 && ok, [])
    else (false,false,route c (qWho x) cmd.2.2)
  resume x :=
    let c := left x.1
    let cfg := left c
    let j := qWho x.1
    let st := left (ctr x.1)
    let log := right (ctr x.1)
    let body := qSeen x.1
    let req := (a.move body).2.2
    let state := advance (qTag cfg) (qWho cfg) st req x.2
    let next := snocLog log (note st req x.2)
    let reply := respond c j req x.2
    pack c (j + charge req) state next (a.resume (body, reply))

theorem setup_time (sz : Sizes S m q r) :
    ComputableInPolyTime (setup bits m q r) encBits encBits := by
  have w := ComputableInPolyTime.id' (encIn := encBits)
  exact split_time sz (Inspect.qWho_time w) (Inspect.qTag_time w) (ClientView.ctr_time w)

@[fun_prop] theorem pack_time {cfg st log body : A → Word} {j : A → Nat}
    (hc : ComputableInPolyTime cfg enc encBits) (hj : ComputableInPolyTime j enc encUnary)
    (hs : ComputableInPolyTime st enc encBits) (hl : ComputableInPolyTime log enc encBits)
    (hb : ComputableInPolyTime body enc encBits) :
    ComputableInPolyTime (fun a ↦ pack (cfg a) (j a) (st a) (log a) (body a)) enc encBits :=
  pair_time hc (pair_time (unaryWord_time hj) (pair_time (pair_time hs hl) hb))

theorem drive_time (sz : Sizes S m q r) {a : Driver} (time : a.Time) :
    (drive bits m q r a).Time where
  boot := by
    have w := ComputableInPolyTime.id' (encIn := encBits)
    have d := setup_time sz
    have input := pair_time (left_time (right_time w))
      (pair_time (left_time d) (Inspect.qSeen_time w))
    exact pack_time (right_time d) (.const 0) (.const absent) (.const []) (time.boot.comp input)
  move := by
    have w := ComputableInPolyTime.id' (encIn := encBits)
    have c := left_time w
    have cfg := left_time c
    have cmd := time.move.comp (Inspect.qSeen_time w)
    have ok := ClientView.checkShadow_time (Inspect.qWho_time cfg)
      (length_bits.comp (right_time (right_time cfg))) (ClientView.ctr_time w)
    have stop := (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true).prod
      ((bool_and' cmd.snd'.fst' ok).prod (.const (encOut := encBits) []))
    have req := route_time c (Inspect.qWho_time w) cmd.snd'.snd'
    exact cmd.fst'.ite stop ((ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod req))
  resume := by
    have w := ComputableInPolyTime.fst encBits encBits
    have y := ComputableInPolyTime.snd encBits encBits
    have c := left_time w
    have cfg := left_time c
    have j := Inspect.qWho_time w
    have st := left_time (ClientView.ctr_time w)
    have log := right_time (ClientView.ctr_time w)
    have body := Inspect.qSeen_time w
    have req := (time.move.comp body).snd'.snd'
    have state := advance_time (Inspect.qTag_time cfg) (Inspect.qWho_time cfg) st req y
    have next := snocLog_time log (note_time st req y)
    have reply := respond_time c j req y
    exact pack_time c (unary_add' j (charge_time req)) state next
      (time.resume.comp (body.prod reply))

variable {τ : Type}

def actor (k : Nat) (t : Tape bits q r z)
    (C : Actor (User M) (Phase.Answer (User M) (P z) (bits z)) τ) :=
  let a := options t
  Phase.Meter.wrap (Phase.cap (q z+1) (clipped q z k)) a.1.hi (a.1.front a.2) C

def store (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) (e : τ → Word)
    (s : Phase.Meter.State (User (m z)) (P z) τ) :=
  pack (config m k t) s.calls (cache (q z) s.cache) (logCode s.log.reverse) (e s.body)

variable {k : Nat} {t : Tape bits q r z}
    {C : Actor (User (m z)) (Phase.Answer (User (m z)) (P z) (bits z)) τ}
    {g : Phase.Seen (User (m z)) (P z)} {qs : List (Query (User (m z)))} {j : Nat} {s : τ}

theorem asked {v : Phase.Meter.State (User (m z)) (P z) τ} {r' : Request (User (m z))}
    (go : ((actor (P := P) k t C).move v).value = .inr r') :
    ∃ req, (C.move v.body).value = .inr req :=
  Phase.Meter.original _ _ C go

theorem replied (k : Nat) (t : Tape bits q r z) (g : Phase.Seen (User (m z)) (P z))
    (qs : List (Query (User (m z)))) (j : Nat) (req : Request (User (m z)))
    (go : (C.move s).value = .inr req) (y : Phase.Answer (User (m z)) (P z) (bits z)) :
    ((actor (P := P) k t C).resume (Phase.Meter.pack s g qs j) y).value =
      Phase.Meter.pack (C.resume s
        (Phase.respond ((options t).1.front (options t).2) j req y)).value
        (Phase.advance g req y) (Phase.record g req y :: qs) (j+req.cost) :=
  Phase.Meter.reply _ _ _ C s g qs j req go y

theorem setup_value (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) (tags y : Word) :
    setup bits m q r (windowInput k (clientInput z (toss t) tags y)) =
      pair (toss (first t)) (config m k t) := by
  simp only [setup, windowInput, clientInput, qWho, qTag, ctr, left_pair, right_pair,
    size_unary, value]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient
