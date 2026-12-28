module

public import Proofs.BeeKEM.PPT.Frontier.AfterBase
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.After

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q r d : Nat → Nat} {S : Setup P bits} {W : Wire P}

def countB (M Q k : Nat) (tape tr : Word) : Nat :=
  Inspect.selectedCount (M+1) fun j ↦
    !Inspect.allowBit M Q k (left (right tr)) j && readBit tape j

private theorem countB_time {A : Type} {enc : A ↪ Word}
    {M Q k : A → Nat} {tape tr : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (htape : ComputableInPolyTime tape enc encBits)
    (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun x ↦ countB (M x) (Q x) (k x) (tape x) (tr x)) enc encUnary := by
  have x := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have log := left_time (right_time (ht.comp x))
  have allow := Inspect.allowBit_time (hm.comp x) (hq.comp x) (hk.comp x) log j
  have flag := readBit_time.comp ((htape.comp x).prod j)
  exact Inspect.selectedCount_time (unary_add' hm (.const 1)) (bool_and' (bool_not.comp allow) flag)

theorem countB_value {M : Nat} (Q k : Nat) (t : Transcript (User M)) (tail : Word) :
    countB M Q k (List.ofFn (free t) ++ tail) (reportCode Q t) = (rest k t).card := by
  apply Inspect.selectedCount_value
  intro u
  have flag : readBit (List.ofFn (free t) ++ tail) u.val = free t u := by
    rw [readBit,List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact u.isLt)]
    exact readBit_ofFn (free t) u
  rw [Bool.and_eq_true,Bool.not_eq_true',flag,rest,Finset.mem_filter,reportCode,
    right_pair,left_pair,LeafChoice.blocked,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact and_congr (iff_of_eq (congrArg (· = false) (Inspect.allowBit_value (Q := Q) k t (.inl u))))
    Iff.rfl

def gate (m q d : Nat → Nat) : Moving.Gate := fun y ↦
  let z := y.1.1.1.1
  let k := y.1.1.1.2
  let tape := y.1.1.2
  let i := y.1.2
  let h := Varying.height q z
  Ranking.affordable (Ranking.countA (m z) (q z) h k i y.2) (countB (m z) (q z) k tape y.2)
    (Ranking.countC (m z) (q z) h k i y.2) (Ranking.countE (m z) (q z) h k i y.2) (d z)

theorem gate_time (p : Inputs S W m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    Moving.Gate.Fast (gate m q d) := by
  have card := ComputableInPolyTime.fst Layers.cardEncoding encBits
  have tr := ComputableInPolyTime.snd Layers.cardEncoding encBits
  have z := card.fst'.fst'.fst'
  have k := card.fst'.fst'.snd'
  have hm := p.size.members.comp z
  have hq := p.size.queries.comp z
  have hh := p.size.height.comp z
  exact Ranking.affordable_time (Ranking.countA_time hm hq hh k card.snd' tr)
    (countB_time hm hq k card.fst'.snd' tr) (Ranking.countC_time hm hq hh k card.snd' tr)
    (Ranking.countE_time hm hq hh k card.snd' tr) (time.comp z)

theorem gate_iff (m q r d : Nat → Nat) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (t : Transcript (User (m z)))
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (hit : Screen.Accept k i.val t) :
    Moving.pass m q (Extra.width r (Porch.breadth m)) (gate m q d) z k
      (Extra.join r (Porch.breadth m) z (a,Porch.codeMask (free t))) i t ↔
      price (Varying.positive q z) k i t ≤ d z := by
  have dg := Ranking.dag_bound run
  let hh := Varying.positive q z
  have mask : toss (Extra.join r (Porch.breadth m) z (a,Porch.codeMask (free t))) =
      List.ofFn (free t) ++ toss a :=
    (Notice.toss_join (s := Porch.breadth m) a (Porch.codeMask (free t))).symm.trans
      (congrArg (· ++ toss a) (Porch.codeMask_value m z (free t)))
  simp only [Moving.pass,gate,mask,
    Ranking.affordable_iff,Ranking.countA_value hh k i t dg run hit,countB_value,
    Ranking.countC_value hh k i t dg run hit,Ranking.countE_value hh k i t dg run hit]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.After
