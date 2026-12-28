module

public import Proofs.BeeKEM.PPT.Frontier.RankGate

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

def Each {M Q h : Nat} (hh : 0 < h) (k d : Nat) (x : Transcript (User M)) : Prop :=
  ∀ i : Wide.Slot Q, Screen.Accept k i.val x → Fits hh k i x d

def fullDepth (M Q h k i : Nat) (tr : Word) : Bool :=
  Inspect.walletOK Q k (left (right tr)) (Inspect.flatMask M Q (needed M Q h i tr))

theorem fullDepth_iff {M Q h k : Nat} {hh : 0 < h} {i : Wide.Slot Q}
    {x : Transcript (User M)} (run : Replay.RealLog Q hh k x) (hit : Screen.Accept k i.val x) :
    fullDepth M Q h k i.val (reportCode Q x) = true ↔ Online.Cuts.Full hh k i x := by
  have coord (c : Neighborhood.Coord M Q) :
      needed M Q h i.val (reportCode Q x) (finSumFinEquiv c).val =
        Neighborhood.value (TracePlan.required hh i x).leaves c :=
    Bool.eq_iff_iff.mpr ((needed_iff hh k i x (dag_bound run) run hit c).trans TracePlan.mem_chosen)
  have tab : Inspect.flatMask M Q (needed M Q h i.val (reportCode Q x)) =
      maskBits (TracePlan.required hh i x).leaves :=
    Prod.ext (bitTab_value (fun u ↦ coord (.inl u))) (bitTab_value (fun j ↦ coord (.inr j)))
  rw [fullDepth, tab, reportCode, right_pair, left_pair, Inspect.walletOK_iff, Online.Cuts.Full,
    TracePlan.full_iff hh, and_iff_right (run.ready hit)]

@[fun_prop] theorem fullDepth_time {A : Type} {enc : A ↪ Word}
    {M Q h k i : A → Nat} {tr : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun y ↦ fullDepth (M y) (Q y) (h y) (k y) (i y) (tr y)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have bit := needed_time (hm.comp a) (hq.comp a) (hh.comp a) (hi.comp a) (ht.comp a) j
  exact Inspect.walletOK_time hq hk (left_time (right_time ht)) (Inspect.flatMask_time hm hq bit)

def every (m q d : Nat → Nat) : EndClient.Code := fun y ↦
  let z := y.1.1
  let k := y.1.2
  let h := Varying.height q z
  allBelow (q z+1) fun i ↦ Inspect.implies (Inspect.targeted (left (right y.2)) i)
    (fullDepth (m z) (q z) h k i y.2 && check (m z) (q z) h k i (d z) y.2)

theorem every_fast {P : Nat → Suite} {bits m q r d : Nat → Nat} {S : Setup P bits}
    (sz : Sizes S m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    EndClient.Fast (every m q d) := by
  let src := encProd (encProd encUnary encUnary) encBits
  have id := ComputableInPolyTime.id' (encIn := src)
  have par := ComputableInPolyTime.fst src encUnary
  have ix := ComputableInPolyTime.snd src encUnary
  have z := par.fst'.fst'
  have k := par.fst'.snd'
  have hm := sz.members.comp z
  have hq := sz.queries.comp z
  have hh := sz.height.comp z
  have target := Inspect.targeted_time (left_time (right_time par.snd')) ix
  have full := fullDepth_time hm hq hh k ix par.snd'
  have fee := check_time hm hq hh k ix (time.comp z) par.snd'
  unfold every EndClient.Fast
  exact allBelow_time (unary_add' (sz.queries.comp id.fst'.fst') (.const 1))
    (Inspect.implies_time target (bool_and' full fee))

theorem every_iff {m q : Nat → Nat} (d : Nat → Nat) (z k : Nat) (x : Transcript (User (m z)))
    (run : Replay.RealLog (q z) (Varying.positive q z) k x) (hit : Game.Accept k true x) :
    every m q d ((z,k),reportCode (q z) x) = true ↔
      Each (Q := q z) (Varying.positive q z) k (d z) x := by
  have target (i : Wide.Slot (q z)) :
      Inspect.targeted (left (right (reportCode (q z) x))) i.val = true ↔ Screen.Accept k i.val x := by
    rw [reportCode, right_pair, left_pair, Inspect.targeted_iff, Screen.Accept, and_iff_right hit]
    simp only [Screen.Marked, Common.Targets, Common.all, true_and]
  simp only [every, allBelow_iff, Inspect.implies_iff, target, Each, Bool.and_eq_true, Fits]
  exact forall_congr' fun i ↦ forall_congr' fun ok ↦
    and_congr (fullDepth_iff run ok) (check_value (d z) run ok)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking
