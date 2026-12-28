module

public import Proofs.BeeKEM.PPT.Frontier.RankBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Common.Pack (Labeling)
open Neighborhood (Coord)

def needed (M Q h i : Nat) (tr : Word) (j : Nat) : Bool :=
  let w := Inspect.flatMask M Q fun l ↦ decide (l ≠ j)
  decide (layerKeep (Moving.pick M Q h w tr) i ≠ h)

def countA (M Q h _k i : Nat) (tr : Word) : Nat :=
  Inspect.selectedCount (M+1) (needed M Q h i tr)

def countB (M Q _h k _i : Nat) (tr : Word) : Nat :=
  Inspect.selectedCount (M+1) fun j ↦ !Inspect.allowBit M Q k (left (right tr)) j

def countC (M Q h _k i : Nat) (tr : Word) : Nat :=
  Inspect.selectedCount (Q+1) fun j ↦ decide (j ≠ i) && needed M Q h i tr (M+1+j)

def countE (M Q _h k i : Nat) (tr : Word) : Nat :=
  Inspect.selectedCount (Q+1) fun j ↦
    decide (j < i) && !Inspect.allowBit M Q k (left (right tr)) (M+1+j)

section Correct

variable {M Q h : Nat}

theorem needed_iff (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (dg : DagBound Q x.dag) (run : Replay.RealLog Q hh k x)
    (hit : Screen.Accept k i.val x) (c : Coord M Q) :
    needed M Q h i.val (reportCode Q x) (finSumFinEquiv c).val = true ↔
      c ∈ TracePlan.chosen (TracePlan.required hh i x) := by
  have room : Nat.clog 2 (Q+2) < h := by
    cases run with
    | mk _ _ _ _ _ _ _ _ enough _ => exact enough
  dsimp only [needed]
  rw [Inspect.flatMask_value, Moving.pick_value hh _ x dg room, layerKeep_value, decide_eq_true_eq,
    ne_eq, Online.pick_full hh, and_iff_right (run.ready hit), Inspect.sub_except_iff, ne_eq,
    not_not, TracePlan.mem_chosen]

theorem countA_value (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (dg : DagBound Q x.dag) (run : Replay.RealLog Q hh k x) (hit : Screen.Accept k i.val x) :
    countA M Q h k i.val (reportCode Q x) = (Online.Cuts.initial hh i x).card := by
  apply Inspect.selectedCount_value
  intro b
  rw [Online.Cuts.initial, Finset.mem_toLeft]
  exact needed_iff hh k i x dg run hit (.inl b)

theorem countB_eq (Q h k i : Nat) (x : Transcript (User M)) :
    countB M Q h k i (reportCode Q x) = (LeafChoice.blocked k x).card := by
  apply Inspect.selectedCount_value
  intro b
  rw [reportCode, right_pair, left_pair, Bool.not_eq_true', LeafChoice.mem_blocked (q := Q) (h := h)]
  exact iff_of_eq (congrArg (· = false) (Inspect.allowBit_value (Q := Q) k x (.inl b)))

theorem countB_value (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (_dg : DagBound Q x.dag) (_run : Replay.RealLog Q hh k x) (_hit : Screen.Accept k i.val x) :
    countB M Q h k i.val (reportCode Q x) = (LeafChoice.blocked k x).card :=
  countB_eq Q h k i.val x

theorem countC_value (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (dg : DagBound Q x.dag) (run : Replay.RealLog Q hh k x) (hit : Screen.Accept k i.val x) :
    countC M Q h k i.val (reportCode Q x) = (Online.Cuts.old hh i x).card := by
  apply Inspect.selectedCount_value
  intro j
  rw [Bool.and_eq_true, decide_eq_true_eq, Online.Cuts.old, Finset.mem_erase, Finset.mem_toRight]
  exact and_congr (not_congr Fin.val_inj) (needed_iff hh k i x dg run hit (.inr j))

theorem countE_eq (h k : Nat) (i : Wide.Slot Q) (x : Transcript (User M)) :
    countE M Q h k i.val (reportCode Q x) = (Online.Cuts.held k i x).card := by
  apply Inspect.selectedCount_value
  intro j
  rw [reportCode, right_pair, left_pair, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  have eq : Inspect.allowBit M Q k (logCode x.log) (M+1+j.val) =
      Labeling.permitted k x (.inr j) := Inspect.allowBit_value k x (.inr j)
  rw [eq]
  constructor
  · exact fun ⟨lt, off⟩ ↦ (Online.Cuts.row_off lt).mpr off
  intro mem
  have lt : j < i := Replay.Nearby.before (Finset.mem_inter.mp (Finset.mem_toRight.mp mem)).1
  exact ⟨lt, (Online.Cuts.row_off lt).mp mem⟩

theorem countE_value (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (_dg : DagBound Q x.dag) (_run : Replay.RealLog Q hh k x) (_hit : Screen.Accept k i.val x) :
    countE M Q h k i.val (reportCode Q x) = (Online.Cuts.held k i x).card :=
  countE_eq h k i x

end Correct

section Time

variable {A : Type} {enc : A ↪ Word} {M Q h k i j : A → Nat} {tr : A → Word}

@[fun_prop] theorem needed_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ht : ComputableInPolyTime tr enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun y ↦ needed (M y) (Q y) (h y) (i y) (tr y) (j y)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have l := ComputableInPolyTime.snd enc encUnary
  have w := Inspect.flatMask_time (f := fun y l ↦ decide (l ≠ j y)) hM hQ
    (l.decide_ne (hj.comp par))
  exact (layerKeep_time (Moving.pick_time hM hQ hh w ht) hi).decide_ne hh

@[fun_prop] theorem countA_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (_hk : ComputableInPolyTime k enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun y ↦ countA (M y) (Q y) (h y) (k y) (i y) (tr y)) enc encUnary := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact Inspect.selectedCount_time (unary_add' hM (.const 1))
    (needed_time (hM.comp par) (hQ.comp par) (hh.comp par) (hi.comp par) (ht.comp par) j)

@[fun_prop] theorem countB_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (_hh : ComputableInPolyTime h enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (_hi : ComputableInPolyTime i enc encUnary)
    (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun y ↦ countB (M y) (Q y) (h y) (k y) (i y) (tr y)) enc encUnary := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have log := left_time (right_time (ht.comp par))
  exact Inspect.selectedCount_time (unary_add' hM (.const 1))
    (bool_not.comp (Inspect.allowBit_time (hM.comp par) (hQ.comp par) (hk.comp par) log j))

@[fun_prop] theorem countC_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (_hk : ComputableInPolyTime k enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun y ↦ countC (M y) (Q y) (h y) (k y) (i y) (tr y)) enc encUnary := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have slot := unary_add' (unary_add' (hM.comp par) (.const 1)) j
  have test := needed_time (hM.comp par) (hQ.comp par) (hh.comp par) (hi.comp par) (ht.comp par) slot
  exact Inspect.selectedCount_time (unary_add' hQ (.const 1))
    (bool_and' (j.decide_ne (hi.comp par)) test)

@[fun_prop] theorem countE_time (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (_hh : ComputableInPolyTime h enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun y ↦ countE (M y) (Q y) (h y) (k y) (i y) (tr y)) enc encUnary := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have slot := unary_add' (unary_add' (hM.comp par) (.const 1)) j
  have log := left_time (right_time (ht.comp par))
  have free := Inspect.allowBit_time (hM.comp par) (hQ.comp par) (hk.comp par) log slot
  exact Inspect.selectedCount_time (unary_add' hQ (.const 1))
    (bool_and' (unary_lt' j (hi.comp par)) (bool_not.comp free))

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking
