module

public import Proofs.BeeKEM.PPT.Frontier.RangesBlock
public import Proofs.BeeKEM.PPT.Frontier.RangesCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels Levels.Online
open Levels.Online.Adaptive (Policy Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

namespace Ranges

variable {M Q d : Nat}

open Inspect (someBelow someBelow_iff someBelow_time hasUpgrade hasUpgrade_iff hasUpgrade_time)

def init (M Q d j : Nat) : Word := bitTab (M+1) fun x ↦ !(banned M Q d j x 0)

def row (M Q d j : Nat) (tr : Word) (l : Nat) : Bool :=
  someBelow (M+1) fun x ↦
    hasUpgrade (left (right tr)) x (l+1) &&
    !(banned M Q d j x (counter tr l x % (Q+2)))

def rows (M Q d j : Nat) (tr : Word) : Word :=
  bitTab (Q+1) (row M Q d j tr)

theorem init_value (M Q d j : Nat) : init M Q d j = List.ofFn (policy M Q d j).initial := by
  refine bitTab_value fun b ↦ ?_
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, banned_iff]
  simp only [policy,Adaptive.Ordinal.Chart.policy,RunBook.chart,decide_eq_true_eq]

theorem row_value (d j : Nat) (t : Transcript (User M)) (ok : DagBound Q t.dag)
    (l : Wide.Slot Q) : row M Q d j (reportCode Q t) l.val = (policy M Q d j).rows t l := by
  let D := RunBook.chart Q (RunBook.denies (book M Q d j))
  change _ = (D.row t l).value
  rw [Bool.eq_iff_iff, D.row_iff, row, someBelow_iff]
  apply exists_congr
  intro b
  rw [Bool.and_eq_true,counter_value t ok]
  simp only [reportCode,left_pair,right_pair,hasUpgrade_iff]
  rw [Bool.not_eq_true',← Bool.not_eq_true,banned_iff]
  simp only [D,RunBook.chart,Adaptive.Ordinal.index,decide_eq_true_eq]

theorem rows_value (d j : Nat) (t : Transcript (User M)) (ok : DagBound Q t.dag) :
    rows M Q d j (reportCode Q t) = List.ofFn ((policy M Q d j).rows t) :=
  bitTab_value (row_value d j t ok)

variable {A : Type} {enc : A ↪ Word} {m q j l : A → Nat} {tr : A → Word}

@[fun_prop] theorem init_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ init (m a) (q a) d (j a)) enc encBits := by
  have a := ComputableInPolyTime.fst enc encUnary
  have x := ComputableInPolyTime.snd enc encUnary
  exact bitTab_time (unary_add' hm (.const 1))
    (bool_not.comp (banned_time d (hm.comp a) (hq.comp a) (hj.comp a) x (.const 0)))

@[fun_prop] theorem row_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (ht : ComputableInPolyTime tr enc encBits) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun a ↦ row (m a) (q a) d (j a) (tr a) (l a)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encUnary
  have x := ComputableInPolyTime.snd enc encUnary
  have u := hasUpgrade_time (left_time (right_time (ht.comp a))) x (unary_add' (hl.comp a) (.const 1))
  have v := unary_mod' (counter_time (ht.comp a) (hl.comp a) x) (unary_add' (hq.comp a) (.const 2))
  exact someBelow_time (unary_add' hm (.const 1))
    (bool_and' u (bool_not.comp (banned_time d (hm.comp a) (hq.comp a) (hj.comp a) x v)))

@[fun_prop] theorem rows_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun a ↦ rows (m a) (q a) d (j a) (tr a)) enc encBits := by
  have a := ComputableInPolyTime.fst enc encUnary
  have l := ComputableInPolyTime.snd enc encUnary
  exact bitTab_time (unary_add' hq (.const 1)) (row_time d (hm.comp a) (hq.comp a) (hj.comp a)
    (ht.comp a) l)

end Ranges

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
