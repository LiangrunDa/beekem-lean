import Scratch.BeeKEMPPT.Research.global.TrialDirect
import Proofs.BeeKEM.PPT.Frontier.Turn
import Proofs.BeeKEM.PPT.Frontier.TreeBuilder

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

section
variable {D : Suite} {M Q b : ℕ}

def sent (passed : Bool) (a : Public.Frame (User M) D)
    (v : Option (Bool × Phase.Answer (User M) D b)) : Bool × PublicAnswer D M b :=
  ((v.map Prod.fst).getD passed, ⟨a.state,v.map Prod.snd,a.op,a.seen,false⟩)

def step (I : Public.Inputs (User M) D) (k : ℕ) (i : Wide.Slot Q)
    (t : ℕ → Bits b) (pad : Bits b) (out : Public.Root (User M) D → Bits b)
    {N : ℕ} (x : Pairs D N) (post : Bool) (y : Bits b) (passed : Bool)
    (s : Public.State (User M) D) (req : Request (User M)) :=
  let a := I.plain k s req
  let use := if post && !Record.Original.ready I k x s req then none
    else Public.move i.val t pad y out passed req a
  sent passed a use

def print (S : Setup P bits) (W : Wire P) (z Q : ℕ)
    (v : Bool × PublicAnswer (P z) M (bits z)) := (v.1, resultCode S W z Q v.2)

end

def samples (S : Setup P bits) (m q r : ℕ → ℕ) (z : ℕ) (ω : Word) :=
  tab (q z+1) fun i ↦ (slips S m q r z ω i 0 0).2.2.2

def answer (z i op : ℕ) (ω pairs t : Word) :=
  let j := rowSlot (q z) op
  if j = i then message S z (S.fill z)
  else p.program.share (z,left (keyAt p z ω pairs j (treeDepth t)), (tagAt p z ω j).2)

def send (i cost op : ℕ) (passed : Bool) (pad y sample actual : Word) :=
  let e := op-1
  if e = i ∧ passed = false then
    if cost = 1 then (true,present (labelWord 7 y)) else (passed,absent)
  else
    let real := if e = i then pad else actual
    let v := if cost = 1 ∧ e < i then sample else real
    (passed,present (labelWord 7 v))

def report (z i cost op : ℕ) (passed : Bool) (ω pairs t y : Word) :=
  let pad := message S z (S.fill z)
  let sample := sampleAt (q z) pad (samples S m q r z ω) (op-1)
  send i cost op passed pad y sample (answer p z i op ω pairs t)

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))

theorem samples_value :
    samples S m q r z (join S z a w) = samplesCode w.2 := by
  apply tab_eq
  intro k
  rw [first_value z a w k]
  rfl

theorem answer_value (v : Public.Root (User (m z)) (P z)) :
    answer p z i.val v.op (join S z a w) (poolCode S W z x) (treeCode W z v.tree) =
      List.ofFn (Record.Original.reply S z i w x v) := by
  simp only [answer, rowSlot_value, Fin.val_inj, Record.Original.reply, treeDepth_value,
    keyAt_value, pairCode, left_pair, tagAt_value]
  split
  · rfl
  · exact p.good.share z _ _

theorem report_value (v : Public.Root (User (m z)) (P z)) (req : Request (User (m z)))
    (passed : Bool) (y : Bits (bits z)) (s : Public.State (User (m z)) (P z))
    (op : ℕ) (seen : View) :
    let a₀ : Public.Frame (User (m z)) (P z) := ⟨s,.inr (some v),op,seen,false⟩
    let b := Public.move i.val (Position.extend w.2 (S.pad z)) (S.pad z) y
      (Record.Original.reply S z i w x) passed req a₀
    report p z i.val req.cost v.op passed (join S z a w) (poolCode S W z x)
      (treeCode W z v.tree) (List.ofFn y) =
      ((b.map Prod.fst).getD passed, maybeCode (responseCode S W z) (b.map Prod.snd)) := by
  have pad : message S z (S.fill z) = List.ofFn (S.pad z) := rfl
  simp only [report, pad, samples_value, sampleAt_value, answer_value, send, Public.move,
    Public.omitRoot]
  split_ifs <;> rfl

end

section
variable {A : Type} {enc : A ↪ Word} {z i cost op : A → ℕ} {passed : A → Bool}
    {ω pairs t pad y sample actual : A → Word}

include p in
theorem samples_time (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) :
    ComputableInPolyTime (fun a ↦ samples S m q r (z a) (ω a)) enc encBits := by
  refine tab_time (unary_add' (p.size.queries.comp hz) (.const 1)) ?_
  have b := ComputableInPolyTime.fst enc encUnary
  exact (slips_time p (hz.comp b) (hw.comp b) (ComputableInPolyTime.snd enc encUnary)
    (.const 0) (.const 0)).snd'.snd'.snd'

theorem answer_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ho : ComputableInPolyTime op enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ answer p (z a) (i a) (op a) (ω a) (pairs a) (t a)) enc encBits := by
  have j := rowSlot_time (p.size.queries.comp hz) ho
  have lo := left_time (keyAt_time p hz hw hr j (treeDepth_time ht))
  have tag := (tagAt_time p hz hw j).snd'
  exact (j.decide_eq' hi).ite_decide ((pad_time p.size p.good).comp hz)
    (p.good.time.share.comp (hz.prod (lo.prod tag)))

theorem send_time (hi : ComputableInPolyTime i enc encUnary)
    (hc : ComputableInPolyTime cost enc encUnary) (ho : ComputableInPolyTime op enc encUnary)
    (hb : ComputableInPolyTime passed enc encBool)
    (hp : ComputableInPolyTime pad enc encBits) (hy : ComputableInPolyTime y enc encBits)
    (hs : ComputableInPolyTime sample enc encBits) (ha : ComputableInPolyTime actual enc encBits) :
    ComputableInPolyTime (fun a ↦ send (i a) (cost a) (op a) (passed a) (pad a) (y a)
      (sample a) (actual a)) enc (encProd encBool encBits) := by
  have e := unary_sub' ho (.const 1)
  have hit := e.decide_eq' hi
  have ask := hc.decide_eq' (.const 1)
  have cond := decide_and hit (hb.decide_eq' (.const false))
  have earlier := decide_and ask (unary_lt' e hi)
  have real := hit.ite_decide hp ha
  have v := earlier.ite_decide hs real
  have ans := hb.prod (present_time (labelWord_time (.const 7) v))
  have use := (ComputableInPolyTime.const (encIn:=enc) (encOut:=encBool) true).prod
    (present_time (labelWord_time (.const 7) hy))
  exact cond.ite_decide (ask.ite_decide use (hb.prod (.const absent))) ans

theorem report_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime cost enc encUnary)
    (ho : ComputableInPolyTime op enc encUnary) (hb : ComputableInPolyTime passed enc encBool)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (ht : ComputableInPolyTime t enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ report p (z a) (i a) (cost a) (op a) (passed a)
      (ω a) (pairs a) (t a) (y a)) enc (encProd encBool encBits) := by
  have pad := (pad_time p.size p.good).comp hz
  have sample := sampleAt_time (p.size.queries.comp hz) pad (samples_time p hz hw) (unary_sub' ho (.const 1))
  exact send_time hi hc ho hb pad hy sample (answer_time p hz hi ho hw hr ht)

end
#print axioms report_value
#print axioms report_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
