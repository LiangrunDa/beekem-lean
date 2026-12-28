module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackChannel
public import Proofs.BeeKEMVariants.D1.Protocol.LogicTrace
public import Proofs.BeeKEMVariants.D1.Tables.FlatTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Core

structure Front where
  start : ℕ → Word
  step : ℕ → ℕ → Word → Word → Word → Word → Word
  limit : ℕ → ℕ → ℕ

structure Front.Time (f : Front) : Prop where
  start : ComputableInPolyTime f.start encUnary encBits
  limit : ∀ {X : Type} {e : X ↪ Word} {M Q : X → ℕ},
    ComputableInPolyTime M e encUnary → ComputableInPolyTime Q e encUnary →
    ComputableInPolyTime (fun x ↦ f.limit (M x) (Q x)) e encUnary
  step : ∀ {X : Type} {e : X ↪ Word} {M Q : X → ℕ} {old new d site : X → Word},
    ComputableInPolyTime M e encUnary → ComputableInPolyTime Q e encUnary →
    ComputableInPolyTime old e encBits → ComputableInPolyTime new e encBits →
    ComputableInPolyTime d e encBits → ComputableInPolyTime site e encBits →
    ComputableInPolyTime (fun x ↦ f.step (M x) (Q x) (old x) (new x) (d x) (site x)) e encBits

def save (i : ℕ) (ledger db d site : Word) :=
  pair (unaryWord i) (pair ledger (pair db (pair d site)))

def counter (s : Word) := Inspect.qTag s
def ledger (s : Word) := left (right s)
def db (s : Word) := left (right (right s))
def decision (s : Word) := left (right (right (right s)))
def site (s : Word) := right (right (right (right s)))
def page (x : Word) := right (right x)

variable (f : Front)

def budget (m Q : ℕ) :=
  pairBudget Q (pairBudget (D1Logic.stateBound m Q)
    (pairBudget (Flat.bookBound (m+1) Q Q)
      (pairBudget (10*m+Q+32) (f.limit (m+1) Q))))

def start (m Q : ℕ) :=
  save 0 (D1Logic.start m Q 0) (Flat.initial (m+1) Q) [] (f.start (m+1))

def advance (m Q : ℕ) (s req : Word) :=
  let st := ledger s
  let d := D1Logic.resolve Q st false req
  let new := D1Logic.tick m Q st false req d
  save (counter s + 1) new (Flat.next (m+1) Q (counter s) (db s) (left st) d) d
    (f.step (m+1) Q (left st) (left new) d (site s))

def channel (m q : ℕ → ℕ) (send : Args → Word) : Channel where
  room z := budget f (m z) (q z+1)
  initial z := start f (m z) (q z+1)
  update x := let z := Inspect.qTag x.1
              advance f (m z) (q z+1) (page x.1) x.2.1
  notify := send

section Time

variable {X : Type} {e : X ↪ Word} {s w v d u : X → Word} {m Q : X → ℕ}

@[fun_prop] theorem save_time (hm : ComputableInPolyTime m e encUnary)
    (hw : ComputableInPolyTime w e encBits) (hv : ComputableInPolyTime v e encBits)
    (hd : ComputableInPolyTime d e encBits) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ save (m x) (w x) (v x) (d x) (u x)) e encBits :=
  pair_time (TreeStack.unary_time hm) (pair_time hw (pair_time hv (pair_time hd hu)))

@[fun_prop] theorem counter_time (h : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ counter (s x)) e encUnary := Inspect.qTag_time h
@[fun_prop] theorem ledger_time (h : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ ledger (s x)) e encBits := left_time (right_time h)
@[fun_prop] theorem db_time (h : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ db (s x)) e encBits := left_time (right_time (right_time h))
@[fun_prop] theorem decision_time (h : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ decision (s x)) e encBits :=
  left_time (right_time (right_time (right_time h)))
@[fun_prop] theorem site_time (h : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ site (s x)) e encBits :=
  right_time (right_time (right_time (right_time h)))
@[fun_prop] theorem page_time (h : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ page (s x)) e encBits := right_time (right_time h)

theorem budget_time (hf : f.Time) (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x ↦ budget f (m x) (Q x)) e encUnary := by
  have lim := hf.limit (unary_add' hm (.const 1)) hq
  unfold budget pairBudget
  fun_prop

theorem start_time (hf : f.Time) (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x ↦ start f (m x) (Q x)) e encBits :=
  save_time (.const 0) (D1Logic.start_time hm hq (.const 0))
    (Flat.initial_time (unary_add' hm (.const 1)) hq) (.const [])
    (hf.start.comp (unary_add' hm (.const 1)))

theorem advance_time (hf : f.Time) (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime Q e encUnary) (hs : ComputableInPolyTime s e encBits)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ advance f (m x) (Q x) (s x) (w x)) e encBits := by
  have st := ledger_time hs
  have d := D1Logic.resolve_time hq st (.const false) hw
  have new := D1Logic.tick_time hm hq st (.const false) hw d
  have m1 := unary_add' hm (.const 1)
  exact save_time (unary_add' (counter_time hs) (.const 1)) new
    (Flat.next_time m1 hq (counter_time hs) (db_time hs) (left_time st) d) d
    (hf.step m1 hq (left_time st) (left_time new) d (site_time hs))

end Time

theorem channel_time {send : Args → Word} (hf : f.Time)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime t encUnary encUnary)
    (hp : ComputableInPolyTime send args encBits) : (channel f m t send).Time := by
  have x := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  have tag := Inspect.qTag_time x.fst'
  have Q := unary_add' hq (.const 1)
  exact ⟨budget_time f hf hm Q,start_time f hf hm Q,
    advance_time f hf (hm.comp tag) (Q.comp tag) (page_time x.fst') x.snd'.fst',hp⟩

theorem secure {s : ℕ → ℕ} {send : Args → Word} {B : ℕ → Type}
    {V : Side.Family P bits m r B}
    (p : Inputs S W m t r) (hs : ComputableInPolyTime s encUnary encUnary)
    (h : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits p.program.pair p.program.share)
    (hf : f.Time) (hp : ComputableInPolyTime send args encBits)
    (ok : Side.Uniform S W m t r V) : Side.Secure p s (channel f m t send).feed V :=
  Side.word_security p hs h ((channel f m t send).fast s t
    (channel_time f hf p.size.members p.size.queries hp)) ok

end Core

end BeeKEMVariants.Dynamic.Feedback
