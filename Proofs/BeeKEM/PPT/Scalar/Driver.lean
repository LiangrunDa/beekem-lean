module

public import Proofs.BeeKEM.PPT.Frontier.HostBudget
public import Proofs.BeeKEM.PPT.Frontier.HostProof
public import Proofs.BeeKEM.PPT.Scalar.Response
public import Proofs.BeeKEM.PPT.Scalar.Budget

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)

variable {X : Type} {enc : X ↪ Word}

structure Code (X : Type) where
  m : X → ℕ
  q : X → ℕ
  k : X → ℕ
  space : X → ℕ
  post : X → Bool
  boot : X → Word
  watch : X → Word → Word → Word
  play : X → Bool → Word → Word → Bool × Word

def wrapped (a : Driver) : Driver := { a with
  resume := fun z ↦ if hasEvent z.2 then a.resume (z.1,right z.2) else z.1 }

theorem wrapped_time {a : Driver} (ha : a.Time) : (wrapped a).Time := by
  have u := ComputableInPolyTime.fst encBits encBits
  have v := ComputableInPolyTime.snd encBits encBits
  exact ⟨ha.boot,ha.move,(hasEvent_time v).ite (ha.resume.comp (u.prod (right_time v))) u⟩

def active (st log : Word) (passed : Bool) := Fields.pair [] (hostWord st 0 log passed)

theorem active_time {A : Type} {tag : A ↪ Word} {st log : A → Word} {passed : A → Bool}
    (hs : ComputableInPolyTime st tag encBits) (hl : ComputableInPolyTime log tag encBits)
    (hp : ComputableInPolyTime passed tag encBool) :
    ComputableInPolyTime (fun x ↦ active (st x) (log x) (passed x)) tag encBits :=
  pair_time (.const []) (hostWord_time hs (.const 0) hl hp)

def handle (post : Bool) (host req mark : Word) (a : Bool × Word) : Word × Word :=
  if hasEvent host then (host,absent)
  else if !post && hasEvent mark then (present mark,absent)
  else
    let v := Host.advance (right host) req a.2
    if hasEvent v.2 then
      (active (left v.1) (Host.logPart v.1) (post && a.1),v.2)
    else (present (if post then [false] else absent),absent)

def emit (k q : ℕ) (post : Bool) (host : Word) (guess : Bool) : Word :=
  if hasEvent host then right host else
    if post then
      let w := right host
      [(Host.won w && Inspect.predicate (Host.reportGraph q (left w)) (Host.logPart w) k) && guess]
    else absent

theorem handle_time {A : Type} {tag : A ↪ Word} {post : A → Bool} {host req mark : A → Word}
    {a : A → Bool × Word}
    (hp : ComputableInPolyTime post tag encBool)
    (hh : ComputableInPolyTime host tag encBits) (hr : ComputableInPolyTime req tag encBits)
    (hm : ComputableInPolyTime mark tag encBits)
    (ha : ComputableInPolyTime a tag (encProd encBool encBits)) :
    ComputableInPolyTime (fun x ↦ handle (post x) (host x) (req x) (mark x) (a x))
      tag (encProd encBits encBits) := by
  have v := Host.advance_time (right_time hh) hr ha.snd'
  have z := ComputableInPolyTime.const (encIn := tag) (encOut := encBits) absent
  have done := hh.prod z
  have intercept := (present_time hm).prod z
  have fail := (present_time (hp.ite (.const [false]) (.const absent))).prod z
  have live := active_time (left_time v.fst') (Host.logPart_time v.fst') (bool_and' hp ha.fst')
  exact (hasEvent_time hh).ite done
    ((bool_and' (bool_not.comp hp) (hasEvent_time hm)).ite intercept
      ((hasEvent_time v.snd').ite (live.prod v.snd') fail))

theorem emit_time {A : Type} {tag : A ↪ Word} {k q : A → ℕ} {post guess : A → Bool}
    {host : A → Word} (hk : ComputableInPolyTime k tag encUnary)
    (hq : ComputableInPolyTime q tag encUnary) (hp : ComputableInPolyTime post tag encBool)
    (hh : ComputableInPolyTime host tag encBits) (hg : ComputableInPolyTime guess tag encBool) :
    ComputableInPolyTime (fun x ↦ emit (k x) (q x) (post x) (host x) (guess x)) tag encBits := by
  have w := right_time hh
  have ok := Inspect.predicate_time (Host.reportGraph_time hq (left_time w)) (Host.logPart_time w) hk
  have b := bool_and' (bool_and' (Host.won_time w) ok) hg
  have bit : ComputableInPolyTime (fun v : Bool ↦ [v]) encBool encBits := of_eq fun _ ↦ rfl
  exact (hasEvent_time hh).ite w (hp.ite (bit.comp b) (.const absent))

namespace Code

variable (B : Code X)

structure Time (enc : X ↪ Word) : Prop where
  m : ComputableInPolyTime B.m enc encUnary
  q : ComputableInPolyTime B.q enc encUnary
  k : ComputableInPolyTime B.k enc encUnary
  space : ComputableInPolyTime B.space enc encUnary
  post : ComputableInPolyTime B.post enc encBool
  boot : ComputableInPolyTime B.boot enc encBits
  watch : ComputableInPolyTime (fun y : (X × Word) × Word ↦ B.watch y.1.1 y.1.2 y.2)
    (encProd (encProd enc encBits) encBits) encBits
  play : ComputableInPolyTime (fun y : ((X × Bool) × Word) × Word ↦ B.play y.1.1.1 y.1.1.2 y.1.2 y.2)
    (encProd (encProd (encProd enc encBool) encBits) encBits) (encProd encBool encBits)

def system : Service X Word where
  count x := B.q x + 1
  start x := (active (Fields.pair absent (emptyTable (B.m x) (B.q x))) [] false, B.boot x)
  call y :=
    let x := y.1.1
    let host := y.1.2
    let st := left (right host)
    handle (B.post x) host y.2 (B.watch x st y.2) (B.play x (Host.won (right host)) st y.2)
  emit y := emit (B.k y.1.1) (B.q y.1.1) (B.post y.1.1) y.1.2 y.2

variable {B}

theorem Time.system (hB : B.Time enc) : B.system.Time enc encBits := by
  have emp := pair_time (.const absent) (emptyTable_time hB.m hB.q)
  refine ⟨unary_add' hB.q (.const 1), (active_time emp (.const []) (.const false)).prod hB.boot, ?_,?_⟩
  · have h := ComputableInPolyTime.fst (encProd enc encBits) encBits
    have req := ComputableInPolyTime.snd (encProd enc encBits) encBits
    have w := right_time h.snd'
    have st := left_time w
    exact handle_time (hB.post.comp h.fst') h.snd' req
      (hB.watch.comp ((h.fst'.prod st).prod req))
      (hB.play.comp (((h.fst'.prod (Host.won_time w)).prod st).prod req))
  have h := ComputableInPolyTime.fst (encProd enc encBits) encBool
  have g := ComputableInPolyTime.snd (encProd enc encBits) encBool
  exact emit_time (hB.k.comp h.fst') (hB.q.comp h.fst') (hB.post.comp h.fst') h.snd' g

end Code

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)

variable {X : Type} {enc : X ↪ Word}

namespace Code
variable (B : Code X)

def liveCap (x : X) :=
  2 * B.space x + 2 * Inspect.logBudget (B.m x) (B.q x) + 10

def reqCap (x : X) := 8 * B.m x + 2 * B.q x + 30

structure Budget (enc : X ↪ Word) (bound : ℕ → ℕ) where
  limit : ℕ → ℕ
  c : ℕ
  d : ℕ
  start : ∀ x, (B.boot x).length ≤ limit (enc x).length
  call : ∀ x (host req : Word), host.length ≤ B.liveCap x → req.length ≤ B.reqCap x →
    let out := B.system.call ((x,host),req)
    out.1.length ≤ limit (enc x).length ∧ out.2.length ≤ limit (enc x).length
  frame : ∀ x, let U := limit (enc x).length
    2 * (B.liveCap x + U) + 1 + bound U ≤ PPT.Frontier.capacity enc c d x

variable {B} {bound : ℕ → ℕ}

theorem Time.liveCap (hB : B.Time enc) : ComputableInPolyTime B.liveCap enc encUnary :=
  unary_add' (unary_add' (unary_mul' (.const 2) hB.space)
      (unary_mul' (.const 2) (Inspect.logBudget_time hB.m hB.q))) (.const 10)

theorem Time.reqCap (hB : B.Time enc) : ComputableInPolyTime B.reqCap enc encUnary :=
  unary_add' (unary_add' (unary_mul' (.const 8) hB.m)
      (unary_mul' (.const 2) hB.q)) (.const 30)

theorem Time.budget (hB : B.Time enc) (hp : PolynomiallyBounded bound) :
    Nonempty (B.Budget enc bound) := by
  obtain ⟨a,b,boot⟩ := hB.boot.polyBounded_length.exists_le
  obtain ⟨e,f,call⟩ := hB.system.call.polyBounded_length.exists_le
  obtain ⟨l,j,live⟩ := hB.liveCap.polyBounded_length.exists_le
  obtain ⟨u,v,short⟩ := hB.reqCap.polyBounded_length.exists_le
  simp only [TreeStack.size_unary, encBits_apply] at boot live short
  let H := fun n : ℕ ↦ l * (n+1)^j
  let R := fun n : ℕ ↦ u * (n+1)^v
  let L := fun n : ℕ ↦ a * (n+1)^b + e * (4*n + 2*H n + R n + 4)^f
  have pH : PolynomiallyBounded H := by unfold H; fun_prop
  have pR : PolynomiallyBounded R := by unfold R; fun_prop
  have pL : PolynomiallyBounded L := by unfold L; fun_prop
  have total : PolynomiallyBounded (fun n ↦ 2 * (H n + L n) + 1 + bound (L n)) :=
    (((PolynomiallyBounded.const 2).mul (pH.add pL)).add (.const 1)).add (hp.comp pL)
  obtain ⟨c,d,room⟩ := polynomiallyBounded_iff_le.mp total
  refine ⟨L,c,d,fun x ↦ (boot x).trans (Nat.le_add_right _ _), ?_,?_⟩
  · intro x host req len size
    have h := call ((x,host),req)
    simp only [length_encProd, encBits_apply] at h
    have lh : host.length ≤ H (enc x).length := len.trans (live x)
    have lr : req.length ≤ R (enc x).length := size.trans (short x)
    have k : 2*(B.system.call ((x,host),req)).1.length + 1 +
        (B.system.call ((x,host),req)).2.length ≤ L (enc x).length := by
      refine h.trans (le_trans ?_ (Nat.le_add_left _ _))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    dsimp only
    omega
  intro x
  refine le_trans ?_ (room (enc x).length)
  have hx : B.liveCap x ≤ H (enc x).length := live x
  omega

def run (J : B.Budget enc bound) (a : Driver) :=
  B.system.run (wrapped a) enc J.c J.d

theorem Time.run (hB : B.Time enc) {a : Driver} (ha : a.Time) (J : B.Budget enc bound) :
    ComputableInPolyTime (Code.run J a) enc encBits :=
  hB.system.run (wrapped_time ha) _ _

end Code

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)

variable {X : Type} {enc : X ↪ Word}

open Record Record.Original

structure Scene (D : Suite) (M Q n : ℕ) where
  I : Public.Inputs (User M) D
  k : ℕ
  i : Wide.Slot Q
  t : ℕ → Bits n
  pad : Bits n
  out : Public.Root (User M) D → Bits n
  N : ℕ
  pairs : Pairs D N
  post : Bool
  y : Bits n

namespace Scene

variable {D : Suite} {M Q n : ℕ} (H : Scene D M Q n)

abbrev State (D : Suite) (M : ℕ) := Public.State (User M) D
abbrev Answer (D : Suite) (M n : ℕ) := Controller.Reply n (Reply (User M) D)
abbrev Player (D : Suite) (M n : ℕ) := Strategy (User M) (Answer D M n)

def peek (s : State D M) (req : Request (User M)) :=
  if H.post then none else Original.inspect H.i s req

def datum := if H.post then H.y else H.pad

def response (passed : Bool) (s : State D M) (req : Request (User M)) :=
  if H.post && !Original.ready H.I H.k H.pairs s req then none
  else Public.move H.i.val H.t H.pad H.datum H.out (H.post && passed) req (H.I.plain H.k s req)

def priorLog (log : List (Query (User M))) (u : Transcript (User M)) : Transcript (User M) :=
  ⟨u.dag, log ++ u.log, u.guess, false⟩

def result (code : Sender D M → Word) (s : State D M)
    (log : List (Query (User M))) (passed : Bool) (v : Player D M n) : Word :=
  if H.post then
    [Wide.judge H.k ((Original.finish H.I H.k H.i H.t H.pad H.out H.pairs H.y passed s v).map
      (priorLog log))]
  else
    maybeCode code (Original.seek H.I H.k H.i H.t H.pad H.out s v)

theorem priorLog_step (s : State D M) (log : List (Query (User M))) (r : Request (User M))
    (tr : Transcript (User M)) :
    priorLog log (tr.record r (H.I.plain H.k s r)) =
      priorLog (log ++ [r.record (H.I.plain H.k s r)]) tr := by
  simp [priorLog,Transcript.record]

theorem result_ask (code : Sender D M → Word) (s : State D M)
    (log : List (Query (User M))) (passed : Bool) (req : Request (User M))
    (next : Answer D M n → Player D M n) :
    H.result code s log passed (.ask req next) =
      match H.peek s req with
      | some v => present (code v)
      | none =>
        match H.response passed s req with
        | none => if H.post then [false] else absent
        | some v =>
          let a := H.I.plain H.k s req
          H.result code a.state (log ++ [req.record a]) v.1 (next v.2) := by
  cases post : H.post
  · simp only [result,peek,response,datum,post,Bool.false_eq_true,ite_false,Bool.false_and,
      Original.seek]
    cases Original.inspect H.i s req with
    | some x => rfl
    | none =>
      cases Public.move H.i.val H.t H.pad H.pad H.out false req (H.I.plain H.k s req) <;> rfl
  simp only [result,peek,response,datum,post,ite_true,Bool.true_and,Original.finish]
  cases ready : Original.ready H.I H.k H.pairs s req with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true,ite_false,ite_true]
    cases Public.move H.i.val H.t H.pad H.y H.out passed req (H.I.plain H.k s req) with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, Option.map_map,Function.comp_def,priorLog_step]

theorem ready_short (s : State D M) (req : Request (User M)) :
    Original.ready H.I H.k H.pairs s (shortRequest Q req) =
      Original.ready H.I H.k H.pairs s req := by
  cases req with
  | create u xs => cases xs <;> rfl
  | _ => rfl

theorem peek_short (s : State D M) (req : Request (User M)) :
    H.peek s (shortRequest Q req) = H.peek s req := by
  rcases s with ⟨_ | g, u⟩ <;> cases req with
  | create u xs => cases xs <;> rfl
  | _ => rfl

theorem response_short (passed : Bool) (s : State D M) (req : Request (User M))
    (room : Public.boundary s.1 ≤ Q+2) :
    H.response passed s (shortRequest Q req) = H.response passed s req := by
  simp only [response,ready_short,shortRequest_plain H.I H.k s req room,
    Public.move,shortRequest_cost]

theorem result_stop (code : Sender D M → Word) (s : State D M) (log : List (Query (User M)))
    (passed guess : Bool) (hg : DagBound Q (Public.graph s)) :
    H.result code s log passed (.stop guess) =
      if H.post then
        [(passed && Inspect.predicate (dagCode Q (Public.graph s)) (logCode log) H.k) && guess]
      else absent := by
  cases h : H.post
  · simp only [result, h, Bool.false_eq_true, ite_false, Original.seek]
    rfl
  simp only [result,h,ite_true,Original.finish]
  cases passed
  · rfl
  simp only [ite_true,Option.map_some,Bool.true_and]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Wide.judge_iff,Option.some.injEq,exists_eq_left',Game.Accept,priorLog,List.append_nil,
    Bool.and_eq_true,Inspect.predicate_iff hg]

end Scene

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)

variable {X : Type} {enc : X ↪ Word}

open Record Record.Original
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {H : Scene (P z) M Q (bits z)} {B : Code X} {x : X}
    {a : Driver} {bound : ℕ → ℕ} {J : B.Budget enc bound}

def sender (W : Wire P) (z : ℕ) (v : Sender (P z) M) :=
  Fields.pair (unaryWord v.1.val) (treeCode W z v.2)

def live (W : Wire P) (z : ℕ) (H : Scene (P z) M Q (bits z))
    (s : Scene.State (P z) M) (log : List (Query (User M))) (passed : Bool) :=
  active (stateCode W z Q s) (logCode log) (H.post && passed)

structure Matches (S : Setup P bits) (W : Wire P) (z : ℕ)
    (H : Scene (P z) M Q (bits z)) (B : Code X) (x : X)
    (U : Scene.State (P z) M → Prop) : Prop where
  members : B.m x = M
  queries : B.q x = Q
  window : B.k x = H.k
  phase : B.post x = H.post
  initial : U (none,∅)
  step : ∀ s, U s → Public.boundary s.1 < Q+2 → ∀ req, U (H.I.plain H.k s req).state
  size : ∀ s, U s → Public.boundary s.1 ≤ Q+2 → (stateCode W z Q s).length ≤ B.space x
  watch : ∀ s, U s → Public.boundary s.1 < Q+2 → ∀ req,
    B.watch x (stateCode W z Q s) (requestCode req) =
      maybeCode (sender W z) (Original.inspect H.i s req)
  play : ∀ s, U s → Public.boundary s.1 < Q+2 → ∀ req passed,
    B.play x passed (stateCode W z Q s) (requestCode req) =
      TrialRun.print S W z Q
        (TrialRun.step H.I H.k H.i H.t H.pad H.out H.pairs H.post H.datum passed s req)

def change (S : Setup P bits) (W : Wire P) (z : ℕ) (H : Scene (P z) M Q (bits z))
    (s : Scene.State (P z) M) (log : List (Query (User M))) (passed : Bool)
    (req : Request (User M)) : Word × Word :=
  match H.peek s req with
  | some v => (present (present (sender W z v)),absent)
  | none =>
    match H.response passed s req with
    | none => (present (if H.post then [false] else absent),absent)
    | some v =>
      let a := H.I.plain H.k s req
      (live W z H a.state (log ++ [req.record a]) v.1,present (responseCode S W z v.2))

variable {U : Scene.State (P z) M → Prop}

theorem has_live (st log : Word) (passed : Bool) : hasEvent (active st log passed) = false := by
  simp [active,hasEvent,left_pair]

theorem has_present (w : Word) : hasEvent (present w) = true := by
  simp [present,hasEvent,left_pair]

theorem has_absent : hasEvent absent = false := by
  simp [absent,hasEvent,left_pair]

theorem record_sent (passed : Bool) (req : Request (User M)) (a : Public.Frame (User M) (P z))
    (v : Option (Bool × Phase.Answer (User M) (P z) (bits z))) :
    req.record (sent passed a v).2 = req.record a := by
  cases req <;> rfl

theorem Matches.call (ok : Matches S W z H B x U)
    (s : Scene.State (P z) M) (hs : U s) (room : Public.boundary s.1 < Q+2)
    (log : List (Query (User M))) (passed : Bool) (req : Request (User M)) :
    B.system.call ((x,live W z H s log passed),requestCode req) =
      change S W z H s log passed req := by
  have right : Fields.right (live W z H s log passed) =
      hostWord (stateCode W z Q s) 0 (logCode log) (H.post && passed) := right_pair _ _
  have left : Fields.left (Fields.right (live W z H s log passed)) = stateCode W z Q s := by
    rw [right,hostWord,left_pair]
  have none : hasEvent (live W z H s log passed) = false := has_live _ _ _
  dsimp only [Code.system]
  rw [left, right, Host.won_value, ok.watch s hs room, ok.play s hs room,ok.phase]
  let a := H.I.plain H.k s req
  let v := H.response passed s req
  change handle H.post (live W z H s log passed) (requestCode req)
      (maybeCode (sender W z) (Original.inspect H.i s req))
      ((sent (H.post && passed) a v).1,resultCode S W z Q (sent (H.post && passed) a v).2)
      = _
  rw [handle,none,right,Host.advance_value S W z Q _ _ _ _ req _ rfl, record_sent]
  simp only [change,live,Scene.peek,Host.logPart_value]
  rw [show H.response passed s req = v from rfl]
  generalize Original.inspect H.i s req = o
  cases H.post <;> cases o <;> cases v <;>
    simp [sent,maybeCode,has_present,has_absent,hostWord,left_pair,a]

theorem change_short (S : Setup P bits) (W : Wire P) (z : ℕ) (H : Scene (P z) M Q (bits z))
    (s : Scene.State (P z) M) (room : Public.boundary s.1 ≤ Q+2)
    (log : List (Query (User M))) (passed : Bool) (req : Request (User M)) :
    change S W z H s log passed (shortRequest Q req) = change S W z H s log passed req := by
  have eq : logCode (log ++ [(shortRequest Q req).record (H.I.plain H.k s req)]) =
      logCode (log ++ [req.record (H.I.plain H.k s req)]) := by
    simp [logCode,shortRequest_record]
  simp only [change,H.peek_short s req,H.response_short passed s req room,
    shortRequest_plain H.I H.k s req room,live,eq]

structure Good (Q : ℕ) (U : Scene.State (P z) M → Prop)
    (s : Scene.State (P z) M) (log : List (Query (User M))) : Prop where
  stable : U s
  room : Public.boundary s.1 ≤ log.length + 1
  within : Inspect.Within log.length s.1
  entries : ∀ e ∈ log, (queryCode e).length ≤ Inspect.entryBudget M Q

theorem Matches.first (ok : Matches S W z H B x U) : Good Q U (none,∅) [] :=
  ⟨ok.initial,le_rfl,.empty,fun _ h ↦ nomatch h⟩

theorem Matches.after (ok : Matches S W z H B x U)
    {s : Scene.State (P z) M} {log : List (Query (User M))}
    (hs : Good Q U s log) (le : log.length < Q+1) (req : Request (User M)) :
    let a := H.I.plain H.k s req
    Good Q U a.state (log ++ [req.record a]) := by
  have room := hs.room.trans_lt (Nat.succ_lt_succ le)
  dsimp only
  refine ⟨ok.step s hs.stable room req,?_,?_,?_⟩
  · rw [List.length_append,List.length_singleton]
    exact (H.I.plain_growth H.k s req).trans (Nat.succ_le_succ hs.room)
  · rw [List.length_append,List.length_singleton]
    exact hs.within.plain H.I H.k req
  intro e mem
  rcases List.mem_append.mp mem with h|h
  · exact hs.entries e h
  rw [List.mem_singleton.mp h]
  refine Inspect.entryBudget_le req _ (hs.within.op le.le H.I H.k req) ?_
  rintro u rfl
  exact hs.within.snap le.le H.I H.k u

theorem Matches.live_size (ok : Matches S W z H B x U)
    {s : Scene.State (P z) M} {log : List (Query (User M))}
    (hs : Good Q U s log) (le : log.length ≤ Q+1) (passed : Bool) :
    (live W z H s log passed).length ≤ B.liveCap x := by
  have state := ok.size s hs.stable (hs.room.trans (Nat.succ_le_succ le))
  have l : (logCode log).length ≤ Inspect.logBudget M Q := by
    refine listBudget_le (by simpa using le) ?_
    intro y hy
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hy
    exact hs.entries e mem
  have f : (flagCode (H.post && passed)).length ≤ 1 := by unfold flagCode; split <;> decide
  simp only [live,active,hostWord,TreeStack.size_pair,List.length_nil,unaryWord_length,
    Code.liveCap,ok.members,ok.queries]
  omega

theorem Matches.lengths (ok : Matches S W z H B x U) (J : B.Budget enc bound)
    {s : Scene.State (P z) M} {log : List (Query (User M))}
    (hs : Good Q U s log) (le : log.length < Q+1)
    (passed : Bool) (req : Request (User M)) :
    let r := change S W z H s log passed req
    r.1.length ≤ J.limit (enc x).length ∧ r.2.length ≤ J.limit (enc x).length := by
  have room := hs.room.trans_lt (Nat.succ_lt_succ le)
  have t : (requestCode (shortRequest Q req)).length ≤ B.reqCap x := by
    rw [Code.reqCap,ok.members,ok.queries]
    exact shortRequest_length Q req
  have v := J.call x _ _ (ok.live_size hs le.le passed) t
  rw [ok.call s hs.stable room, change_short S W z H s room.le] at v
  exact v

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)

variable {X : Type} {enc : X ↪ Word}

open Record Record.Original
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {H : Scene (P z) M Q (bits z)} {B : Code X} {x : X}
    {a : Driver} {bound : ℕ → ℕ} {J : B.Budget enc bound}

variable {U : Scene.State (P z) M → Prop}

def cap (J : B.Budget enc bound) (x : X) := PPT.Frontier.capacity enc J.c J.d x

def roll (J : B.Budget enc bound) (a : Driver) (x : X) (n : ℕ) (v : Word) : Word :=
  B.system.result (wrapped a) x
    ((fun s ↦ (B.system.advance (wrapped a) x s).take (cap J x))^[n] v)

theorem frame_short (J : B.Budget enc bound) (x : X) (host user : Word)
    (hs : host.length ≤ B.liveCap x + J.limit (enc x).length)
    (hu : user.length ≤ bound (J.limit (enc x).length)) :
    (frame (host,user)).length ≤ cap J x := by
  refine le_trans ?_ (J.frame x)
  simp only [frame,length_encProd,encBits_apply]
  omega

theorem roll_fixed (n : ℕ) (v : Word)
    (short : v.length ≤ cap J x) (fix : B.system.advance (wrapped a) x v = v) :
    roll J a x n v = B.system.result (wrapped a) x v := by
  have h : (B.system.advance (wrapped a) x v).take (cap J x) = v := by
    rw [fix,List.take_of_length_le short]
  exact congrArg _ (Function.iterate_fixed (f := fun s ↦
    (B.system.advance (wrapped a) x s).take (cap J x)) h n)

theorem roll_ask (n : ℕ) (host actor req : Word)
    (ask : a.move actor = (false,false,req)) (u : Word × Word)
    (call : B.system.call ((x,host),req) = u) :
    roll J a x (n+1) (frame (host,actor)) =
      roll J a x n ((frame (u.1,(wrapped a).resume (actor,u.2))).take (cap J x)) := by
  simp only [roll,Function.iterate_succ_apply]
  congr 3
  simp only [Service.advance,unpair_frame,wrapped,ask,Bool.false_eq_true,ite_false,call]

theorem roll_done (J : B.Budget enc bound) (a : Driver) (x : X) (n : ℕ)
    (v actor : Word) (hs : (present v).length ≤ J.limit (enc x).length)
    (hu : actor.length ≤ bound (J.limit (enc x).length)) :
    roll J a x n ((frame (present v,(wrapped a).resume (actor,absent))).take (cap J x)) = v := by
  have h := frame_short J x _ _ (hs.trans (Nat.le_add_left _ _)) hu
  have resume : (wrapped a).resume (actor,absent) = actor := by
    simp only [wrapped,has_absent,Bool.false_eq_true,ite_false]
  rw [resume,List.take_of_length_le h,roll_fixed n _ h]
  · simp only [Service.result,unpair_frame,Code.system,emit,has_present,ite_true]
    rw [present,right_pair]
  simp only [Service.advance,unpair_frame,Code.system,handle,has_present,ite_true,resume]
  split <;> rfl

theorem Matches.stop (ok : Matches S W z H B x U)
    (s : Scene.State (P z) M) (log : List (Query (User M))) (passed : Bool)
    (hg : DagBound Q (Public.graph s)) (actor : Word)
    (v : Bool ⊕ Request (User M)) (move : a.move actor = command requestCode v) :
    B.system.result (wrapped a) x (frame (live W z H s log passed,actor)) =
      H.result (sender W z) s log passed (.stop (Actor.final v)) := by
  have guess : ((a.move actor).1 && (a.move actor).2.1) = Actor.final v := by
    rw [move]
    cases v <;> rfl
  rw [H.result_stop _ _ _ _ _ hg]
  simp only [Service.result,unpair_frame,wrapped,guess,Code.system,ok.window,ok.queries,ok.phase,
    emit,live,has_live,Bool.false_eq_true,ite_false]
  simp only [active,right_pair,Host.won_value,
    Host.logPart_value]
  simp only [hostWord,left_pair,Host.reportGraph_value]
  cases H.post <;> rfl

variable {τ : Type} {V : Actor.Code (P z) M (bits z) τ} {e : τ → Word}
    {start : Scene.Answer (P z) M (bits z) → Word}

theorem Matches.live_short (ok : Matches S W z H B x U) (J : B.Budget enc bound)
    (acts : Acts a V requestCode start (responseCode S W z) e (Q+1) bound)
    {s : Scene.State (P z) M} {log : List (Query (User M))} {v : τ} (passed : Bool)
    (hs : Good Q U s log) (le : log.length ≤ Q+1)
    (reach : Limited V start (responseCode S W z) (J.limit (enc x).length) log.length v) :
    (frame (live W z H s log passed,e v)).length ≤ cap J x :=
  frame_short J x _ _ ((ok.live_size hs le passed).trans (Nat.le_add_right _ _))
    (acts.size _ _ _ reach le)

set_option maxHeartbeats 650000 in
theorem Matches.drive (ok : Matches S W z H B x U) (J : B.Budget enc bound)
    (acts : Acts a V requestCode start (responseCode S W z) e (Q+1) bound)
    (n : ℕ) {s : Scene.State (P z) M} {log : List (Query (User M))} {v : τ} (passed : Bool)
    (hs : Good Q U s log) (fuel : log.length + n = Q+1)
    (reach : Limited V start (responseCode S W z) (J.limit (enc x).length) log.length v) :
    roll J a x n (frame (live W z H s log passed,e v)) =
      H.result (sender W z) s log passed (V.compile n v) := by
  induction n generalizing s log v passed with
  | zero =>
    have le := Nat.le_of_eq (Nat.add_zero log.length ▸ fuel)
    exact ok.stop s log passed (hs.within.bound le) _ _ (acts.move _ _ reach.reached le)
  | succ n ih =>
    have lt : log.length < Q+1 := by omega
    have mv := acts.move _ _ reach.reached lt.le
    rw [Actor.compile]
    cases action : (V.move v).value with
    | inl b =>
      rw [action] at mv
      rw [roll_fixed _ _ (ok.live_short J acts passed hs lt.le reach)]
      · exact ok.stop s log passed (hs.within.bound lt.le) _ _ mv
      simp only [Service.advance,unpair_frame,wrapped,mv,command,ite_true]
    | inr req =>
      rw [action] at mv
      have room := hs.room.trans_lt (Nat.succ_lt_succ lt)
      have call := ok.call s hs.stable room log passed req
      have lengths := ok.lengths J hs lt passed req
      have actor := acts.size _ _ _ reach lt.le
      rw [roll_ask n _ _ _ mv _ call]
      dsimp only
      rw [H.result_ask]
      dsimp only [change] at lengths ⊢
      cases hit : H.peek s req with
      | some hit' =>
        rw [hit] at lengths
        exact roll_done J a x n _ _ lengths.1 actor
      | none =>
        rw [hit] at lengths
        cases ans : H.response passed s req with
        | none =>
          rw [ans] at lengths
          exact roll_done J a x n _ _ lengths.1 actor
        | some v' =>
          rw [ans] at lengths
          let reply := v'.2
          have short : (responseCode S W z reply).length ≤ J.limit (enc x).length := by
            have t : (present (responseCode S W z reply)).length ≤ J.limit (enc x).length :=
              lengths.2
            simp only [present,TreeStack.size_pair] at t
            omega
          have updated := ok.after hs lt req
          let t := H.I.plain H.k s req
          let next := (V.resume v reply).value
          let log' := log ++ [req.record t]
          have logLen : log'.length = log.length + 1 := by simp [log']
          have live' : Limited V start (responseCode S W z) (J.limit (enc x).length)
              log'.length next := by
            rw [logLen]
            exact .after reach action reply short
          have resume : (wrapped a).resume (e v,present (responseCode S W z reply)) = e next := by
            simp only [wrapped,has_present,ite_true]
            rw [present,right_pair]
            exact acts.resume _ _ reach.reached lt _ action reply
          change roll J a x n ((frame (live W z H t.state log' v'.1,
            (wrapped a).resume (e v,present (responseCode S W z reply)))).take (cap J x)) = _
          rw [resume,List.take_of_length_le (ok.live_short J acts _ updated
            (show log'.length ≤ Q+1 by omega) live')]
          exact ih _ updated (show log'.length + n = Q+1 by omega) live'

theorem Matches.run (ok : Matches S W z H B x U) (J : B.Budget enc bound)
    (acts : Acts a V requestCode start (responseCode S W z) e (Q+1) bound)
    (init : B.boot x = start (.inl (.ready H.I.initial))) :
    Code.run J a x = H.result (sender W z) (none,∅) [] false
      (V.player (Q+1) (.inl (.ready H.I.initial))) := by
  let y : Scene.Answer (P z) M (bits z) := .inl (.ready H.I.initial)
  have reach : Limited V start (responseCode S W z) (J.limit (enc x).length) 0
      (V.boot y).value := .boot y (init ▸ J.start x)
  have first : B.system.initial (wrapped a) x =
      frame (live W z H (none,∅) [] false,e (V.boot y).value) := by
    simp only [Service.initial,Code.system,wrapped,init,acts.boot,ok.members,ok.queries]
    rw [emptyTable_value]
    simp only [live,stateCode,maybeCode,Bool.and_false]
    rfl
  have short := ok.live_short J acts false ok.first (Nat.zero_le _) reach
  change roll J a x (B.q x+1) ((B.system.initial (wrapped a) x).take (cap J x)) = _
  rw [ok.queries,first,List.take_of_length_le short]
  exact ok.drive J acts (Q+1) false ok.first (Nat.zero_add _) reach

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Record Record.Original
open TrialTape (join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def bundle : Loop.Code Input where
  m x := m x.1
  q x := q x.1
  k x := x.2.1
  space x := TrialRun.space p x.1 x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
  post x := x.2.2.2.2.2.2.2.1
  boot x :=
    clientInput x.1 (TrialRun.client S m q r x.1 x.2.2.2.1)
      (labels p x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)
      (labelWord 0 (initial (m x.1) x.2.2.2.2.2.1))
  watch x := TrialRun.watch x.2.2.1
  play x := TrialRun.play p x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
    x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 550000 in
theorem fast : (bundle p).Time encoding := by
  have idt : ComputableInPolyTime id encoding encoding := id'
  unfold encoding at idt
  have z := idt.fst'
  have k := idt.snd'.fst'
  have i := idt.snd'.snd'.fst'
  have rest := idt.snd'.snd'.snd'
  have ω := rest.fst'
  have label := rest.snd'.fst'
  have pairs := rest.snd'.snd'.fst'
  have tail := rest.snd'.snd'.snd'
  have table := tail.fst'
  have post := tail.snd'.fst'
  have msg := tail.snd'.snd'.fst'
  have y := tail.snd'.snd'.snd'
  have m' := p.size.members.comp z
  refine ⟨m',p.size.queries.comp z,k,space_time p z ω pairs table msg,post,?_,?_,?_⟩
  · have r := labelWord_time (.const 0) (initial_time m' pairs)
    exact pair_time (unaryWord_time z) (pair_time (client_time p z ω)
      (pair_time (labels_time p z i ω label) r))
  · have h := ComputableInPolyTime.fst (encProd encoding encBits) encBits
    exact watch_time (i.comp h.fst') h.snd' (ComputableInPolyTime.snd (encProd encoding encBits) encBits)
  let u := encProd (encProd encoding encBool) encBits
  have h := ComputableInPolyTime.fst u encBits
  have b := h.fst'.fst'
  exact play_time p (z.comp b) (i.comp b) (ω.comp b) (pairs.comp b) (table.comp b) (post.comp b)
    (msg.comp b) (k.comp b) (y.comp b) h.fst'.snd' h.snd' (ComputableInPolyTime.snd u encBits)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Record Record.Original
open TrialTape (join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open Select.Lottery.AddressSampler (rank)

variable {τ : ℕ → Type} {T : Phase.Private.Tagged P bits m q τ r}

section
variable (z k : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (Q : (P z).PK)
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (R : Wide.Table (P z) (m z) (q z) (Varying.height q z)) (msg : Option (Patch (P z)))
    (y : Bits (bits z))
    (valid : ∀ j, (S.K z).sk (x j).1 = (x j).2)

def scene : Loop.Scene (P z) (m z) (q z) (bits z) where
  I := boardAt S z (Varying.positive q z) i w x R msg
  k := k
  i := i
  t := Position.extend w.2 (S.pad z)
  pad := S.pad z
  out := Original.reply S z i w x
  N := _
  pairs := x
  post := msg.isSome
  y := y

def packet (W : Wire P) : Input :=
  (z,k,i.val,join S z a w,W.pk z Q,poolCode S W z x,publicCode W z (allKeys R),msg.isSome,
    (msg.map (patchCode W z)).getD [],List.ofFn (if msg.isSome then y else S.pad z))

include valid in
theorem align :
    Loop.Matches S W z (scene z k w i x R msg y) (bundle p) (packet z k a w i Q x R msg y W)
      (Stable p z (join S z a w) (poolCode S W z x) (publicCode W z (allKeys R))
        ((msg.map (patchCode W z)).getD [])) where
  members := rfl
  queries := rfl
  window := rfl
  phase := rfl
  initial := stable_start p z _ _ _ _
  step s live room req := stable_step p z a w i x R msg valid k s req live room
  size s live le := stable_size p z _ _ _ _ s live le
  watch s _ room req := watch_value W z i s req room.le
  play s _ room req passed :=
    play_value p z a w i x R msg valid k (if msg.isSome then y else S.pad z) passed s req room

theorem init :
    (bundle p).boot (packet z k a w i Q x R msg y W) =
      (channel S W m).initial z (Fields.toss (r := r) (z := z) (rank (r z) a))
        (publicCode W z (tags S z i w Q)) (.inl (.ready (scene z k w i x R msg y).I.initial)) := by
  dsimp only [bundle,packet,scene]
  rw [client_value,labels_value,initial_value S W z (Varying.positive q z) i w x R msg,
    Fields.toss,Equiv.symm_apply_apply]
  rfl

include valid in
theorem full {A : Driver} {bound : ℕ → ℕ} (J : (bundle p).Budget encoding bound)
    {e : τ z → Word}
    (acts : Acts A ((T z (rank (r z) a)).value (tags S z i w Q)).value
      requestCode ((channel S W m).initial z (Fields.toss (r := r) (z := z) (rank (r z) a))
        (publicCode W z (tags S z i w Q))) (responseCode S W z) e (q z+1) bound) :
    Loop.Code.run J A (packet z k a w i Q x R msg y W) =
      let H := scene z k w i x R msg y
      H.result (senderCode W z) (none,∅) [] false
        (localActor T z a (tags S z i w Q) (.inl (.ready H.I.initial))) := by
  simp only [localActor,Actor.select,Phase.Private.read_value,Phase.Private.fix_eq]
  exact (align p z k a w i Q x R msg y valid).run J acts (init p z k a w i Q x R msg y)

end

theorem judge_prior {M : ℕ} (k : ℕ) (v : Option (Transcript (User M))) :
    Wide.judge k (v.map (Loop.Scene.priorLog [])) = Wide.judge k v := by
  cases v <;> rfl

include p in
theorem works (ok : FlexClient (channel S W m) W T) :
    ∃ run : Input → Word, ComputableInPolyTime run encoding encBits ∧ Spec S W T run := by
  obtain ⟨A,bound,hA,hb,ha⟩ := ok
  obtain ⟨J⟩ := (fast p).budget hb
  refine ⟨Loop.Code.run J A,(fast p).run hA J,?_,?_⟩
  · intro z k a w i Q x valid
    obtain ⟨e,acts⟩ := ha z (rank (r z) a) (tags S z i w Q)
    exact full p z k a w i Q x (oldTable x) none (S.pad z) valid J (T := T) acts
  intro z k a w i Q x valid R msg y
  obtain ⟨e,acts⟩ := ha z (rank (r z) a) (tags S z i w Q)
  have t := full p z k a w i Q x R (some msg) y valid J (T := T) acts
  simp only [Loop.Scene.result,scene,Option.isSome_some,ite_true,judge_prior] at t
  exact t

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

end
