module

public import Proofs.BeeKEM.PPT.Frontier.MovingPickRow

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def advance (M Q h : Nat) (w : MaskCode) (log msgs rows : Word) (i : Nat) : Word :=
  let d := best M Q h w log msgs rows i
  (writeTab (Q+1) rows i (unaryWord d)).take (listBudget (Q+1) h)

def fill (M Q h : Nat) (w : MaskCode) (log msgs : Word) : Word :=
  (List.range (Q+1)).foldl (advance M Q h w log msgs) (repeatTab (Q+1) (unaryWord 0))

def pick (M Q h : Nat) (w : MaskCode) (tr : Word) : ProfileCode :=
  let log := left (right tr)
  let msgs := Records.replay M Q h (left tr) log
  (w,fill M Q h w log msgs)

theorem depths_length (E : Evidence M Q h) {n : Nat} (le : n ≤ Q+1) :
    (depths (E.fill n)).length ≤ listBudget (Q+1) h := by
  apply arrBudget_le
  intro i
  rw [unaryWord_length]
  rcases lt_or_ge i.val n with past | later
  · exact ((E.fill_partial le).fits i past).1
  · rw [Grow.untouched E n i later]
    exact Nat.zero_le _

theorem advance_value (F : Mask M Q) (t : Transcript (User M)) (i : Wide.Slot Q) :
    let E := evidence F h t
    advance M Q h (maskBits F) (logCode t.log) (Records.messages M Q h t.dag t.log (Q+1))
      (depths (E.fill i.val)) i.val = depths (E.fill (i.val+1)) := by
  intro E
  have init : (E.fill i.val).initial = F.initial := (E.fill_partial i.isLt.le).init
  dsimp only [advance]
  rw [best_value F t _ init i, write_depths]
  have next : Grow.change (E.fill i.val) i (E.limit i (E.fill i.val)) = E.fill (i.val+1) := by
    rw [Evidence.fill, dite_eq_left i.isLt]
    rfl
  rw [next, List.take_of_length_le (depths_length E i.isLt)]

theorem fill_value (F : Mask M Q) (t : Transcript (User M)) :
    fill M Q h (maskBits F) (logCode t.log) (Records.messages M Q h t.dag t.log (Q+1)) =
      depths (evidence F h t).optimal := by
  suffices ∀ n, n ≤ Q+1 →
      (List.range n).foldl (advance M Q h (maskBits F) (logCode t.log)
        (Records.messages M Q h t.dag t.log (Q+1))) (repeatTab (Q+1) (unaryWord 0)) =
          depths ((evidence F h t).fill n) from this (Q+1) le_rfl
  intro n le
  induction n with
  | zero => exact tab_eq (fun _ ↦ rfl)
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (Nat.le_of_succ_le le), List.foldl_cons,
      List.foldl_nil]
    exact advance_value F t ⟨n,le⟩

theorem pick_value (hh : 0 < h) (F : Mask M Q) (t : Transcript (User M))
    (dg : DagBound Q t.dag) (room : Nat.clog 2 (Q+2) < h) :
    pick M Q h (maskBits F) (reportCode Q t) = profileCode (Online.pick F hh t).profile := by
  dsimp only [pick, reportCode]
  rw [right_pair, left_pair, left_pair, Records.replay_eq dg _ room, fill_value,
    profileCode, Online.Code.leaves, Online.pick, Online.profile_choose]
  rfl

private theorem fill_bound (M Q h : Nat) (w : MaskCode) (log msgs : Word) (l : List Nat) :
    (l.foldl (advance M Q h w log msgs) (repeatTab (Q+1) (unaryWord 0))).length ≤
      listBudget (Q+1) h := by
  induction l using List.reverseRecOn with
  | nil =>
    apply tabBudget_le
    intro _ _
    rw [unaryWord_length]
    exact Nat.zero_le _
  | append_singleton l i _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact List.length_take_le _ _

section Time

variable {M Q h i : A → Nat} {w : A → MaskCode} {log msgs rows tr : A → Word}

private theorem budget_time (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun a ↦ listBudget (Q a+1) (h a)) enc encUnary :=
  unary_mul' (unary_add' hq (.const 1)) (unary_add' (unary_mul' (.const 2) hh) (.const 1))

@[fun_prop] theorem advance_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hw : ComputableInPolyTime w enc maskEncoding) (hl : ComputableInPolyTime log enc encBits)
    (ha : ComputableInPolyTime msgs enc encBits) (hr : ComputableInPolyTime rows enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ advance (M a) (Q a) (h a) (w a)
      (log a) (msgs a) (rows a) (i a)) enc encBits := by
  have level := best_time hm hq hh hw hl ha hr hi
  exact take_time (writeTab_time (unary_add' hq (.const 1)) hr hi (unaryWord_time level))
    (budget_time hq hh)

@[fun_prop] theorem fill_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hw : ComputableInPolyTime w enc maskEncoding) (hl : ComputableInPolyTime log enc encBits)
    (ha : ComputableInPolyTime msgs enc encBits) :
    ComputableInPolyTime (fun a ↦ fill (M a) (Q a) (h a) (w a) (log a) (msgs a))
      enc encBits := by
  have s := ComputableInPolyTime.fst (encProd enc encBits) encUnary
  have i := ComputableInPolyTime.snd (encProd enc encBits) encUnary
  have a := s.fst'
  have next := advance_time (hm.comp a) (hq.comp a) (hh.comp a) (hw.comp a)
    (hl.comp a) (ha.comp a) s.snd' i
  have n := unary_add' hq (.const 1)
  refine foldlWith (step := fun x ↦ advance (M x) (Q x) (h x) (w x) (log x) (msgs x))
    id' (unary_range' n) (repeatTab_time n (.const (unaryWord 0))) next
    (budget_time hq hh).polyBounded_length ?_
  intro x j _
  simpa only [encBits_apply, TreeStack.size_unary] using
    fill_bound (M x) (Q x) (h x) (w x) (log x) (msgs x) ((List.range (Q x+1)).take j)

@[fun_prop] theorem pick_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hw : ComputableInPolyTime w enc maskEncoding) (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun a ↦ pick (M a) (Q a) (h a) (w a) (tr a)) enc profileEncoding :=
  let hl := left_time (right_time ht)
  hw.prod (fill_time hm hq hh hw hl (Records.replay_time hm hq hh (left_time ht) hl))

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving
