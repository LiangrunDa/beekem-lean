import Proofs.BeeKEM.PPT.Frontier.HostBudget
import Proofs.BeeKEM.PPT.Frontier.HostProof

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
