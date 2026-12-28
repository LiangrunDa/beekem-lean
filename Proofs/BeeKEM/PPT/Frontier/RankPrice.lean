module

public import Proofs.BeeKEM.PPT.Frontier.RankBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking

open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word}

def diagonal (b d v i : Nat) : Nat :=
  min (d+1) ((i+b+1) * v / (i+1))

def cappedChoose (a b d : Nat) : Nat :=
  (List.range a).foldl (diagonal b d) 1

def affordable (a b c e d : Nat) : Bool :=
  decide (min (d+1) (cappedChoose a b d * cappedChoose c e d) ≤ d)

theorem diagonal_value (b d i : Nat) :
    diagonal b d (min (d+1) ((i+b).choose i)) i =
      min (d+1) ((i+1+b).choose (i+1)) := by
  rw [diagonal, show i+1+b = i+b+1 by omega]
  rcases le_total (d+1) ((i+b).choose i) with high | low
  · have sat : d+1 ≤ (i+b+1) * (d+1) / (i+1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm (d+1)]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [min_eq_left high, min_eq_left sat, Nat.choose_succ_succ',
      min_eq_left (high.trans (Nat.le_add_right _ _))]
  · rw [min_eq_right low, Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem cappedChoose_value (a b d : Nat) :
    cappedChoose a b d = min (d+1) ((a+b).choose a) := by
  unfold cappedChoose
  induction a with
  | zero => simp [Nat.choose_zero_right]
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      diagonal_value]

private theorem product_le {a b : Nat} (ha : 0 < a) (hb : 0 < b) (d : Nat) :
    min (d+1) (min (d+1) a * min (d+1) b) ≤ d ↔ a*b ≤ d := by
  constructor
  · intro le
    have prod : min (d+1) a * min (d+1) b ≤ d := by omega
    have left := (Nat.le_mul_of_pos_right _ (lt_min (Nat.succ_pos d) hb)).trans prod
    have right := (Nat.le_mul_of_pos_left _ (lt_min (Nat.succ_pos d) ha)).trans prod
    rwa [min_eq_right (show a ≤ d+1 by omega), min_eq_right (show b ≤ d+1 by omega)] at prod
  · intro le
    exact (min_le_right _ _).trans
      ((Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _)).trans le)

theorem affordable_iff (a b c e d : Nat) :
    affordable a b c e d = true ↔ (a+b).choose a * (c+e).choose c ≤ d := by
  rw [affordable, decide_eq_true_eq, cappedChoose_value, cappedChoose_value]
  exact product_le (Nat.choose_pos (Nat.le_add_right _ _))
    (Nat.choose_pos (Nat.le_add_right _ _)) d

private theorem state_le (b d : Nat) (l : List Nat) : l.foldl (diagonal b d) 1 ≤ d+1 := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.succ_pos _
  | append_singleton l i _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact min_le_left _ _

@[fun_prop] theorem cappedChoose_time {a b d : A → Nat}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x ↦ cappedChoose (a x) (b x) (d x)) enc encUnary := by
  have s := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have i := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have limit := unary_add' hd (.const 1)
  have n := unary_add' (unary_add' i (hb.comp s.fst')) (.const 1)
  have value := unary_div' (unary_mul' n s.snd') (unary_add' i (.const 1))
  have step := unary_min' (limit.comp s.fst') value
  refine foldlWith (step := fun x ↦ diagonal (b x) (d x)) id' (unary_range' ha)
    (.const 1) step limit.polyBounded_length ?_
  intro x k _
  simpa only [TreeStack.size_unary] using state_le (b x) (d x) ((List.range (a x)).take k)

@[fun_prop] theorem affordable_time {a b c e d : A → Nat}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (he : ComputableInPolyTime e enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x ↦ affordable (a x) (b x) (c x) (e x) (d x)) enc encBool := by
  have price := unary_mul' (cappedChoose_time ha hb hd) (cappedChoose_time hc he hd)
  exact unary_le' (unary_min' (unary_add' hd (.const 1)) price) hd

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking
