import Scratch.BeeKEMPPT.Research.matrix.PublicTape

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open scoped BigOperators NNReal Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

structure Frame where
  z : ℕ
  d : ℕ
  n : ℕ
  l : ℕ
  c : ℕ
  h : ℕ
  j : ℕ
  v : ℕ
  pad : Word
  a : Word
  b : Word
  k : Word
  x : Word
  t : Word
  u : Word

namespace Frame
variable (C : Local) (f : Frame)

def prior (w : ℕ) := Record.Machine.old C f.z f.n f.l w f.t

def proxyIndex :=
  ((List.range f.n).find? (fun w ↦ decide ((f.prior C w).1 = f.a))).getD f.n

def fallback :=
  let i := f.proxyIndex C
  if i < f.n then (f.prior C i).2 else f.pad

def prev (w : ℕ) : Word × Word :=
  if w = f.v then (f.a, f.pad) else f.prior C w

def main (l : ℕ) : Word × Word :=
  if l = f.j then (f.b, f.pad) else Record.Machine.fresh C f.z f.d f.n f.l l f.t

def address (w : ℕ) : ℕ :=
  let pk := (f.prev C w).1
  ((List.range f.n).find? (fun i ↦ decide ((f.prev C i).1 = pk))).getD w

def birthWord (l : ℕ) : Word :=
  if l + 1 < f.d then (f.main C (l+1)).2 else f.x

def fill (l w : ℕ) : Word :=
  let i := f.address C w
  let r := l*f.n+i
  let n := f.j*f.n+f.v
  let key := if r = n then f.k else if r < n then keyRead f.n f.h l i f.u
    else if l = f.j then C.share (f.z,(f.main C l).1,(f.prev C w).2)
    else C.share (f.z,(f.prev C w).1,(f.main C l).2)
  let msg := if r < n then f.pad else f.birthWord C l
  let coin := Record.Machine.draw f.d f.n f.l f.c l i f.t
  C.encrypt (((f.z,msg),key),coin)

def pack : Word :=
  let book := tab f.n fun w ↦ pair (f.prev C w).1
    (if w = f.v then f.fallback C else (f.prev C w).2)
  let focus := tab f.d fun l ↦ (f.main C l).1
  let table := tab f.d fun l ↦ tab f.n fun w ↦ f.fill C l w
  pair (pair book focus) table

variable {X : Type} {e : X ↪ Word} {C : Local}

structure Fast (e : X ↪ Word) (f : X → Frame) : Prop where
  z : ComputableInPolyTime (fun x ↦ (f x).z) e encUnary
  d : ComputableInPolyTime (fun x ↦ (f x).d) e encUnary
  n : ComputableInPolyTime (fun x ↦ (f x).n) e encUnary
  l : ComputableInPolyTime (fun x ↦ (f x).l) e encUnary
  c : ComputableInPolyTime (fun x ↦ (f x).c) e encUnary
  h : ComputableInPolyTime (fun x ↦ (f x).h) e encUnary
  j : ComputableInPolyTime (fun x ↦ (f x).j) e encUnary
  v : ComputableInPolyTime (fun x ↦ (f x).v) e encUnary
  pad : ComputableInPolyTime (fun x ↦ (f x).pad) e encBits
  a : ComputableInPolyTime (fun x ↦ (f x).a) e encBits
  b : ComputableInPolyTime (fun x ↦ (f x).b) e encBits
  k : ComputableInPolyTime (fun x ↦ (f x).k) e encBits
  x : ComputableInPolyTime (fun x ↦ (f x).x) e encBits
  t : ComputableInPolyTime (fun x ↦ (f x).t) e encBits
  u : ComputableInPolyTime (fun x ↦ (f x).u) e encBits

namespace Fast
variable {f : X → Frame} {l w : X → ℕ} (hf : Fast e f) (ht : LocalTime C)
include hf

theorem comp {Y : Type} {e' : Y ↪ Word} {g : Y → X} (hg : ComputableInPolyTime g e' e) :
    Fast e' (fun y ↦ f (g y)) :=
  ⟨hf.z.comp hg, hf.d.comp hg, hf.n.comp hg, hf.l.comp hg, hf.c.comp hg, hf.h.comp hg,
    hf.j.comp hg, hf.v.comp hg, hf.pad.comp hg, hf.a.comp hg, hf.b.comp hg, hf.k.comp hg,
    hf.x.comp hg, hf.t.comp hg, hf.u.comp hg⟩

include ht

theorem prior_time (hw : ComputableInPolyTime w e encUnary) :
    ComputableInPolyTime (fun x ↦ (f x).prior C (w x)) e (encProd encBits encBits) :=
  Record.Machine.old_time ht hf.z hf.n hf.l hw hf.t

theorem fallback_time :
    ComputableInPolyTime (fun x ↦ (f x).fallback C) e encBits := by
  have X' := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have pub := ((hf.comp X').prior_time ht i).fst'
  have j := optionGetDWithInput
    (findWith (pub.decide_eq' (hf.a.comp X')) id' (unary_range' hf.n)) hf.n
  exact (unary_lt' j hf.n).ite_decide (hf.prior_time ht j).snd' hf.pad

theorem prev_time (hw : ComputableInPolyTime w e encUnary) :
    ComputableInPolyTime (fun x ↦ (f x).prev C (w x)) e (encProd encBits encBits) :=
  (hw.decide_eq' hf.v).ite_decide (hf.a.prod hf.pad) (hf.prior_time ht hw)

theorem main_time (hl : ComputableInPolyTime l e encUnary) :
    ComputableInPolyTime (fun x ↦ (f x).main C (l x)) e (encProd encBits encBits) :=
  (hl.decide_eq' hf.j).ite_decide (hf.b.prod hf.pad)
    (Record.Machine.fresh_time ht hf.z hf.d hf.n hf.l hl hf.t)

theorem address_time (hw : ComputableInPolyTime w e encUnary) :
    ComputableInPolyTime (fun x ↦ (f x).address C (w x)) e encUnary := by
  have X' := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have pub := ((hf.comp X').prev_time ht i).fst'
  have key := (hf.prev_time ht hw).fst'
  exact optionGetDWithInput (findWith (pub.decide_eq' (key.comp X')) id' (unary_range' hf.n)) hw

theorem fill_time (hl : ComputableInPolyTime l e encUnary) (hw : ComputableInPolyTime w e encUnary) :
    ComputableInPolyTime (fun x ↦ (f x).fill C (l x) (w x)) e encBits := by
  have next := unary_add' hl (.const 1)
  have x := (unary_lt' next hf.d).ite_decide (hf.main_time ht next).snd' hf.x
  have addr := hf.address_time ht hw
  have r := unary_add' (unary_mul' hl hf.n) addr
  have n := unary_add' (unary_mul' hf.j hf.n) hf.v
  have early := unary_lt' r n
  have prev := hf.prev_time ht hw
  have main := hf.main_time ht hl
  have group := (hl.decide_eq' hf.j).ite_decide
    (ht.share.comp (hf.z.prod (main.fst'.prod prev.snd')))
    (ht.share.comp (hf.z.prod (prev.fst'.prod main.snd')))
  have key := (r.decide_eq' n).ite_decide hf.k
    (early.ite_decide (keyRead_time hf.n hf.h hl addr hf.u) group)
  have coins := Record.Machine.draw_time hf.d hf.n hf.l hf.c hl addr hf.t
  exact ht.encrypt.comp (((hf.z.prod (early.ite_decide hf.pad x)).prod key).prod coins)

theorem pack_time : ComputableInPolyTime (fun x ↦ (f x).pack C) e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have b := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have j := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have other := (hf.comp a).prev_time ht i
  have val := (i.decide_eq' (hf.v.comp a)).ite_decide ((hf.fallback_time ht).comp a) other.snd'
  have one := (hf.comp (a.comp b)).fill_time ht (i.comp b) j
  have rows := tab_time (f := fun y : X × ℕ ↦ (f y.1).fill C y.2) (hf.n.comp a) one
  exact pair_time (pair_time
    (tab_time (f := fun x w ↦ pair ((f x).prev C w).1
      (if w = (f x).v then (f x).fallback C else ((f x).prev C w).2)) hf.n
      (pair_time other.fst' val))
    (tab_time (f := fun x l ↦ ((f x).main C l).1) hf.d ((hf.comp a).main_time ht i).fst'))
    (tab_time (f := fun x l ↦ tab (f x).n ((f x).fill C l)) hf.d rows)

end Fast
end Frame

#print axioms Frame.Fast.pack_time

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public
