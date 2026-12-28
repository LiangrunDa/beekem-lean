module

public import Proofs.BeeKEM.PPT.Frontier.InspectPair
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

def leakTest (dg log : Word) (k c x : Nat) (v : Word) : Bool :=
  (viewRead v).all fun o ↦ implies (relevant dg log v o) (testPair dg log k c x o)

def predicate (dg log : Word) (k : Nat) : Bool :=
  allChallenge log fun c ↦ allLeak log (leakTest dg log k c)

def pass (c : Bool) (a : CellInput × Word) : Bool :=
  let k := a.1.1.1.1.2
  let dg := left a.2
  let log := left (right a.2)
  let b := readBit (right (right a.2)) 0
  if c then b else predicate dg log k && b

theorem leakTest_iff (h : DagBound Q g) (qs : List (Query (User M)))
    (k c : Nat) (x : User M) (s : View) :
    leakTest (dagCode Q g) (logCode qs) k c x.val (viewCode s) = true ↔
      ∀ o ∈ ctou g qs s, FSU g k qs c x o ∨ PCS g qs c x o ∨ CFS g k qs c x o := by
  simp only [leakTest, viewRead_value, List.all_eq_true, Finset.mem_sort, implies_iff,
    relevant_iff qs s h, testPair_iff qs x h]
  exact ⟨fun test o mem ↦ test o (ctou_seen mem).1 mem, fun test o _ mem ↦ test o mem⟩

theorem predicate_iff (h : DagBound Q g) (qs : List (Query (User M))) (k : Nat) :
    predicate (dagCode Q g) (logCode qs) k = true ↔ BeePred g k qs := by
  simp only [predicate, allChallenge_iff, allLeak_iff, leakTest_iff h, BeePred]

theorem pass_iff {m q r L : Nat → Nat} (t : Ticket m q r L) (src : Word)
    (log : Transcript (User (m t.z))) (h : DagBound (q t.z) log.dag) (c : Bool) :
    pass c (t.input src,reportCode (q t.z) log) = true ↔ Desk.Accepted c t.k log := by
  cases c
  · simp only [pass, Ticket.input, cellInput, reportCode, left_pair, right_pair, ite_false,
      Bool.false_eq_true, Bool.and_eq_true, predicate_iff h, Desk.Accepted, Game.Accept]
    rfl
  · simp only [pass, reportCode, right_pair, ite_true, Desk.Accepted]
    rfl

section Time
variable {dg log v : A → Word} {k x c : A → Nat}

@[fun_prop] theorem leakTest_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a ↦ leakTest (dg a) (log a) (k a) (c a) (x a) (v a))
      enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have o := ComputableInPolyTime.snd enc encUnary
  have old := relevant_time (hd.comp par) (hl.comp par) (hv.comp par) o
  have ok := testPair_time (hd.comp par) (hl.comp par) (hk.comp par) (hc.comp par) (hx.comp par) o
  exact allWith (implies_time old ok) id' (viewRead_time hv)

@[fun_prop] theorem predicate_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a ↦ predicate (dg a) (log a) (k a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have who := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have input := ComputableInPolyTime.fst (encProd (encProd enc encUnary) encUnary) encBits
  have outer := who.comp input
  have root := par.comp outer
  have c := (ComputableInPolyTime.snd enc encUnary).comp outer
  have x := (ComputableInPolyTime.snd (encProd enc encUnary) encUnary).comp input
  have s := ComputableInPolyTime.snd (encProd (encProd enc encUnary) encUnary) encBits
  unfold predicate
  exact allChallenge_time hl (allLeak_time (hl.comp par)
    (leakTest_time (hd.comp root) (hl.comp root) (hk.comp root) c x s))

theorem pass_time (c : Bool) : ComputableInPolyTime (pass c) logEncoding encBool := by
  have cell := ComputableInPolyTime.fst cellEncoding encBits
  have report := ComputableInPolyTime.snd cellEncoding encBits
  have k := window_time.comp cell
  have b := readBit_time.comp ((right_time (right_time report)).prod (.const 0))
  have pred := predicate_time (left_time report) (left_time (right_time report)) k
  cases c
  · exact bool_and' pred b
  · exact b

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
