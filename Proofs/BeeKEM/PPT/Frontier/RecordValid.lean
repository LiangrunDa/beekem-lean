module

public import Proofs.BeeKEM.PPT.Frontier.RecordReplay
public import Proofs.BeeKEM.PPT.Frontier.RecordTest

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

section
variable {M Q h k n : A → Nat} {dg log msgs : A → Word} {R : A → ProfileCode}

@[fun_prop] theorem step_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime dg enc encBits) (hl : ComputableInPolyTime log enc encBits)
    (ha : ComputableInPolyTime msgs enc encBits) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ step (M x) (Q x) (h x) (dg x) (log x) (msgs x) (n x))
      enc encBits := by
  have op := unary_add' hn (.const 1)
  have c := owner_time hd hl
  have tree := treeBuild_time c (unaryWord_time c) ha hd (get_time hd op)
  have new := send_time hm hq hh op hl tree
  exact take_time (writeTab_time (unary_add' hq (.const 2)) ha op new) (budget_time hm hq hh)

private theorem step_growth (M Q h : Nat) (dg log : Word) (l : List Nat) :
    (l.foldl (step M Q h dg log) (initial Q)).length ≤ (initial Q).length + budget M Q h := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.le_add_right _ _
  | append_singleton l i _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (List.length_take_le _ _).trans (Nat.le_add_left _ _)

@[fun_prop] theorem replay_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime dg enc encBits) (hl : ComputableInPolyTime log enc encBits) :
    ComputableInPolyTime (fun x ↦ replay (M x) (Q x) (h x) (dg x) (log x)) enc encBits := by
  have s := ComputableInPolyTime.fst (encProd enc encBits) encUnary
  have j := ComputableInPolyTime.snd (encProd enc encBits) encUnary
  have a := s.fst'
  have st := step_time (hm.comp a) (hq.comp a) (hh.comp a) (hd.comp a) (hl.comp a) s.snd' j
  have start : ComputableInPolyTime (fun x ↦ initial (Q x)) enc encBits :=
    repeatTab_time (unary_add' hq (.const 2)) (.const _)
  refine foldlWith (step := fun x ↦ step (M x) (Q x) (h x) (dg x) (log x))
    id' (unary_range' (unary_add' hq (.const 1))) start st
    (start.polyBounded_length.add (budget_time hm hq hh).polyBounded_length) ?_
  intro x i _
  simpa only [encBits_apply, TreeStack.size_unary] using
    step_growth (M x) (Q x) (h x) (dg x) (log x) ((List.range (Q x+1)).take i)
end

def valid (M Q h k : Nat) (tr : Word) (R : ProfileCode) : Bool :=
  let dg := left tr
  let log := left (right tr)
  accepts M Q h k log (replay M Q h dg log) R

theorem valid_iff (k : Nat) (t : Transcript (User M)) (R : Profile M Q)
    (hg : DagBound Q t.dag) (room : Nat.clog 2 (Q+2) < h) :
    valid M Q h k (reportCode Q t) (profileCode R) = true ↔ (Evidence.byLog Q h k t).Valid R := by
  dsimp only [valid, reportCode]
  rw [left_pair, right_pair, left_pair, replay_eq hg _ room, accepts_iff]

@[fun_prop] theorem valid_time {M Q h k : A → Nat} {tr : A → Word} {R : A → ProfileCode}
    (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime tr enc encBits)
    (hr : ComputableInPolyTime R enc profileEncoding) :
    ComputableInPolyTime (fun x ↦ valid (M x) (Q x) (h x) (k x) (tr x) (R x)) enc encBool :=
  let hl := left_time (right_time ht)
  accepts_time hm hq hh hk hl (replay_time hm hq hh (left_time ht) hl) hr

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
