module

public import Proofs.BeeKEMVariants.D1.Index.RangeQuery

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Program

open Index

inductive Lane where
  | logs | owner | starts | masks | mins | tab
  deriving DecidableEq

abbrev Lane.view (s : Index) : Lane → Bank
  | .logs => s.logs
  | .owner => s.owner
  | .starts => s.starts
  | .masks => s.masks
  | .mins => s.mins
  | .tab => s.tab

inductive Kind where
  | word | flag

abbrev Kind.ty : Kind → Type
  | .word => Nat
  | .flag => Bool

inductive Op : Kind → Type where
  | add : Op .word
  | sub : Op .word
  | low : Op .word
  | band : Op .word
  | bor : Op .word
  | eq : Op .flag
  | lt : Op .flag
  | le : Op .flag
  | bit : Op .flag

abbrev Op.run {α : Kind} : Op α → Nat → Nat → α.ty
  | .add, u, v => u + v
  | .sub, u, v => u - v
  | .low, u, v => min u v
  | .band, u, v => u &&& v
  | .bor, u, v => u ||| v
  | .eq, u, v => decide (u = v)
  | .lt, u, v => decide (u < v)
  | .le, u, v => decide (u ≤ v)
  | .bit, u, v => u.testBit v

inductive Expr : Kind → Type where
  | zero : Expr .word
  | one : Expr .word
  | countReg : Expr .word
  | headReg : Expr .word
  | offReg : Expr .word
  | arg : Expr .word
  | yes : Expr .flag
  | no : Expr .flag
  | half : Expr .word → Expr .word
  | pow : Expr .word → Expr .word
  | peek : Lane → Expr .word → Expr .word
  | op {α : Kind} : Op α → Expr .word → Expr .word → Expr α
  | branch {α : Kind} : Expr .flag → Expr α → Expr α → Expr α

namespace Expr

abbrev eval (s : Index) (x : Nat) {α : Kind} : Expr α → α.ty
  | .zero => 0
  | .one => 1
  | .countReg => s.n
  | .headReg => s.b
  | .offReg => s.r
  | .arg => x
  | .yes => true
  | .no => false
  | .half a => eval s x a / 2
  | .pow a => 2 ^ eval s x a
  | .peek f a => f.view s (eval s x a)
  | .op o a b => o.run (eval s x a) (eval s x b)
  | .branch c a b => if eval s x c then eval s x a else eval s x b

def work {α : Kind} : Expr α → Nat
  | .zero | .one | .countReg | .headReg | .offReg | .arg | .yes | .no => 1
  | .half a => work a + 1
  | .pow a => work a + 2
  | .peek _ a => work a + 6
  | .op _ a b => work a + work b + 3
  | .branch c a b => work c + work a + work b + 1

def both (a b : Expr .flag) := branch a b no
abbrev inc (a : Expr .word) := op .add a one
abbrev dec (a : Expr .word) := op .sub a one

theorem eval_both (s : Index) (x : Nat) (a b : Expr .flag) :
    eval s x (both a b) = (eval s x a && eval s x b) := by
  simp +instances only [both, eval]
  cases eval s x a <;> rfl

end Expr

open Expr

structure Write where
  enable : Expr .flag
  addr : Expr .word
  value : Expr .word

def Write.run (s : Index) (x : Nat) (mem : Bank) (w : Write) : Bank :=
  if eval s x w.enable then put mem (eval s x w.addr) (eval s x w.value) else mem

def Write.work (w : Write) : Nat := w.enable.work + 1 + w.addr.work + w.value.work + 6

structure Batch where
  n : Expr .word
  b : Expr .word
  r : Expr .word
  logs : Write
  owner : Write
  starts : Write
  masks : Write
  mins : Write
  prev : Write
  last : Write

def Batch.run (s : Index) (x : Nat) (a : Batch) : Index :=
  ⟨eval s x a.n, eval s x a.b, eval s x a.r,
    a.logs.run s x s.logs, a.owner.run s x s.owner, a.starts.run s x s.starts,
    a.masks.run s x s.masks, a.mins.run s x s.mins,
    a.last.run s x (a.prev.run s x s.tab)⟩

def Batch.work (a : Batch) : Nat :=
  a.n.work + a.b.work + a.r.work + a.logs.work + a.owner.work + a.starts.work +
    a.masks.work + a.mins.work + a.prev.work + a.last.work + 39

def logWord : Expr .word :=
  .branch (.op .eq .countReg .zero) .zero (inc (.peek .logs (dec (.half (inc .countReg)))))

def origin : Expr .word := .op .sub .countReg .offReg

def maskWord : Expr .word :=
  .op .bor (.op .band (.peek .masks .headReg) (dec (.pow (.op .sub .arg origin)))) (.pow .offReg)

def minWord : Expr .word :=
  .branch (.op .eq .offReg .zero) .arg (.op .low (.peek .mins .headReg) .arg)

def done : Expr .flag :=
  .op .eq (inc .offReg) (inc (.branch (.op .eq .headReg .countReg) logWord (.peek .logs .headReg)))

def needPrev : Expr .flag :=
  both (.op .lt .zero .headReg) (.op .lt (inc .offReg) (inc (.peek .logs (dec .headReg))))

def prevWord : Expr .word :=
  .op .low (.peek .tab (.op .add (.peek .starts (dec .headReg)) .offReg))
    (.peek .tab (.op .add (.peek .starts (.op .sub (dec .headReg) (.pow .offReg))) .offReg))

def append : Batch :=
  ⟨inc .countReg, .branch done (inc .headReg) .headReg, .branch done .zero (inc .offReg),
   ⟨.yes, .countReg, logWord⟩, ⟨.yes, .countReg, .headReg⟩, ⟨.yes, .headReg, origin⟩, ⟨.yes, .headReg, maskWord⟩,
   ⟨.yes, .headReg, minWord⟩, ⟨needPrev, .op .add (.peek .starts (dec .headReg)) (inc .offReg), prevWord⟩,
   ⟨done, origin, minWord⟩⟩

abbrev ownerWord : Expr .word := .peek .owner (dec .arg)
def level : Expr .word := .peek .logs (.op .sub (.op .sub (dec .headReg) ownerWord) (inc .one))

def window (e : Expr .word) : Expr .word :=
  .peek .tab (.op .add (.peek .starts e) level)

def middle : Expr .flag :=
  .branch (.op .lt (inc ownerWord) (dec .headReg))
    (.op .le .arg (.op .low (window (.op .add ownerWord (.pow level)))
      (window (dec (dec .headReg))))) .yes

def pastFull : Expr .flag :=
  .branch (.op .lt (inc ownerWord) .headReg)
    (both middle (.op .le .arg (.peek .mins (dec .headReg)))) .yes

def pastEnd : Expr .flag :=
  .branch (.op .eq .offReg .zero) .yes (.op .le .arg (.peek .mins .headReg))

def probe : Expr .flag :=
  .branch (.op .eq .arg .zero) .yes (.branch (.op .lt .countReg .arg) .no
    (both (.op .bit (.peek .masks ownerWord) (.op .sub (dec .arg) (.peek .starts ownerWord)))
      (.branch (.op .eq ownerWord .headReg) .yes (both pastFull pastEnd))))

theorem probe_eq (s : Index) (t : Nat) : eval s t probe = s.ask t := by
  simp +instances only [probe, eval_both, pastFull, middle, window, level, ownerWord, pastEnd, inc, dec,
    eval, Op.run, Lane.view, decide_eq_true_eq, ask, fullCheck, tailCheck, interior]

theorem done_eq (s : Index) (x : Nat) :
    eval s x done = true ↔ (s.feed x).r = (s.feed x).logs (s.feed x).b + 1 := by
  simp +instances only [done, logWord, inc, dec, eval, Lane.view, Op.run, decide_eq_true_eq, feed, nextLog]
  by_cases eq : s.b = s.n
  · rw [ite_eq_left eq, eq, put_here]
  · rw [ite_eq_right eq, put_other eq]

theorem prev_eq (s : Index) (x : Nat) :
    append.prev.run s x s.tab = advance s.starts s.logs s.tab s.b s.r := by
  simp +instances only [append, Write.run, needPrev, prevWord, inc, dec, eval_both, eval, Op.run, Lane.view,
    Bool.and_eq_true, decide_eq_true_eq, advance]

theorem append_eq (s : Index) (x : Nat) : append.run s x = s.push x := by
  rw [Batch.run, prev_eq]
  simp +instances only [append, Write.run, eval, inc, dec, origin, maskWord, logWord, minWord,
    Lane.view, Op.run, decide_eq_true_eq, ite_true, push]
  split
  · rename_i h
    rw [ite_eq_left ((done_eq s x).mp h)]
    simp +instances only [finish, feed, nextLog, mark, put_here]
  · rename_i h
    rw [ite_eq_right (mt (done_eq s x).mpr h)]
    rfl

theorem append_work : append.work = 478 := by decide
theorem probe_work : probe.work = 322 := by decide

end Proofs.BeeKEM.Variants.C1.Range.Program
