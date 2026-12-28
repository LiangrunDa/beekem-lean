module

public import Proofs.BeeKEM.PPT.Frontier.RangesBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranges

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Inspect

def counter (tr : Word) (j b : Nat) : Nat :=
  ((viewRead (get (left tr) (j+1)) ++ [j+1]).filter fun i ↦
    decide (0 < i) && hasUpgrade (left (right tr)) b i).length

theorem counter_value {M Q : Nat} (t : Transcript (User M)) (ok : DagBound Q t.dag)
    (j : Wide.Slot Q) (b : User M) :
    counter (reportCode Q t) j.val b.val = Adaptive.Ordinal.count t j b := by
  rw [counter,reportCode,left_pair,right_pair,left_pair,get_dagCode ok,viewRead_value,
    ← sort_atEvent,Adaptive.Ordinal.count_later,Scan.later,← Finset.length_sort (r := (· ≤ ·))]
  congr 1
  apply filter_sorted_view
  intro i
  rw [Finset.mem_filter,Bool.and_eq_true,decide_eq_true_eq,hasUpgrade_iff,Scan.mem_updates]

@[fun_prop] theorem counter_time {A : Type} {enc : A ↪ Word} {tr : A → Word} {j b : A → Nat}
    (ht : ComputableInPolyTime tr enc encBits) (hj : ComputableInPolyTime j enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x ↦ counter (tr x) (j x) (b x)) enc encUnary := by
  have cur := unary_add' hj (.const 1)
  have prior := viewRead_time (get_time (left_time ht) cur)
  have ids := (listAppend encUnary).comp (prior.prod ((cons encUnary).comp (cur.prod (.const []))))
  have logs := left_time (right_time ht)
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have hit := bool_and' (unary_lt' (.const 0) i) (hasUpgrade_time (logs.comp par) (hb.comp par) i)
  exact length_list' (filterWith hit id' ids)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranges
