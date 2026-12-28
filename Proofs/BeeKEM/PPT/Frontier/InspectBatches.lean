module

public import Proofs.BeeKEM.PPT.Frontier.InspectCut
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

def batchList (g : DAG) (s : View) : List (List Nat) :=
  if hs : s.Nonempty then batchList g (g.prior s) ++ [(g.batch s).sort] else []
termination_by s.card
decreasing_by exact Finset.card_lt_card (g.prior_lt hs)

theorem batchList_empty (g : DAG) : batchList g ∅ = [] := by
  rw [batchList, dite_eq_right (by simp)]

theorem batchList_step (g : DAG) (hs : s.Nonempty) :
    batchList g s = batchList g (g.prior s) ++ [(g.batch s).sort] := by
  rw [batchList, dite_eq_left hs]

theorem batchList_length (g : DAG) (s : View) :
    (batchList g s).length ≤ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [batchList_step g hs, List.length_append, List.length_singleton]
      exact Nat.succ_le_of_lt ((ih _ (g.prior_lt hs)).trans_lt (Finset.card_lt_card
        (g.prior_lt hs)))
    · rw [batchList, dite_eq_right hs]
      exact Nat.zero_le _

theorem batch_nonempty (g : DAG) (hs : s.Nonempty) : (g.batch s).Nonempty :=
  ⟨g.cut s, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (g.cut_mem hs)).1, le_rfl⟩⟩

theorem batch_singleton_iff (closed : g.Closed s) (i : Nat) :
    (g.batch s).sort = [i] ↔ s = g.atEvent i := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, g.batch_event, Finset.sort_singleton]⟩
  have eq : g.batch s = {i} := by
    simpa only [Finset.sort_toFinset, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq] using congrArg List.toFinset h
  have hi : i ∈ g.batch s := eq.symm ▸ Finset.mem_singleton_self i
  refine Finset.Subset.antisymm (fun j hj ↦ ?_) (g.event_subset closed (g.batch_sub s hi))
  rw [← g.partition s] at hj
  rcases Finset.mem_union.mp hj with hp | hb
  · exact Finset.mem_insert_of_mem (g.before_batch hp hi)
  · exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp (eq ▸ hb)))

theorem prior_append_batch (g : DAG) (s : View) :
    (g.prior s).sort ++ (g.batch s).sort = s.sort := by
  have lt (i : Nat) (hi : i ∈ (g.prior s).sort) (j : Nat) (hj : j ∈ (g.batch s).sort) : i < j :=
    g.ranked (g.before_batch ((Finset.mem_sort _).mp hi) ((Finset.mem_sort _).mp hj))
  have nd : ((g.prior s).sort ++ (g.batch s).sort).Nodup := List.nodup_append.mpr
    ⟨Finset.sort_nodup .., Finset.sort_nodup .., fun i hi j hj ↦ (lt i hi j hj).ne⟩
  have sorted := (List.toFinset_sort (· ≤ ·) nd).2 (List.pairwise_append.mpr
    ⟨Finset.pairwise_sort .., Finset.pairwise_sort .., fun i hi j hj ↦ (lt i hi j hj).le⟩)
  rw [List.toFinset_append, Finset.sort_toFinset, Finset.sort_toFinset, g.partition] at sorted
  exact sorted.symm

theorem batchList_flatten (g : DAG) (s : View) : (batchList g s).flatten = s.sort := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [batchList_step g hs, List.flatten_append, List.flatten_singleton, ih _ (g.prior_lt hs),
        prior_append_batch]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs, batchList_empty]

theorem batchList_mem {ids : List Nat} (h : ids ∈ batchList g s) {i : Nat} (hi : i ∈ ids) :
    i ∈ s := by
  have hit := List.mem_flatten.mpr ⟨ids,h,hi⟩
  rw [batchList_flatten, Finset.mem_sort] at hit
  exact hit

def walkBatches (dg : Word) (ids : List Nat) (n : Nat) : List (List Nat) :=
  let todo := (List.range n).map fun i ↦ batchIds dg ((priorIds dg)^[i] ids)
  (todo.filter fun b ↦ decide (0 < b.length)).reverse

def batches (dg sv : Word) : List (List Nat) :=
  walkBatches dg (viewRead sv) (viewRead sv).length

private theorem walkBatches_succ (dg : Word) (ids : List Nat) (n : Nat) :
    walkBatches dg ids (n+1) =
      if 0 < (batchIds dg ids).length then
        walkBatches dg (priorIds dg ids) n ++ [batchIds dg ids]
      else walkBatches dg (priorIds dg ids) n := by
  unfold walkBatches
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, Function.iterate_zero_apply, List.map_map, Function.comp_def,
    Function.iterate_succ_apply, List.filter_cons, decide_eq_true_eq]
  split <;> simp only [List.reverse_cons]

theorem walkBatches_value (g : DAG) (s : View) (n : Nat)
    (bound : ∀ i ∈ s, i < Q+2) (fuel : s.card ≤ n) :
    walkBatches (dagCode Q g) s.sort n = batchList g s := by
  induction n generalizing s with
  | zero =>
    have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel)
    rw [e, batchList_empty]
    rfl
  | succ n ih =>
    rw [walkBatches_succ, batchIds_value g s bound, priorIds_value g s bound, Finset.length_sort]
    by_cases hs : s.Nonempty
    · rw [ite_eq_left (Finset.card_pos.mpr (batch_nonempty g hs)), batchList_step g hs]
      rw [ih _ (fun i hi ↦ bound i ((g.prior_lt hs).1 hi))
        (Nat.le_of_lt_succ ((Finset.card_lt_card (g.prior_lt hs)).trans_le fuel))]
    · have e := Finset.not_nonempty_iff_eq_empty.mp hs
      simpa [e, DAG.prior, DAG.batch, batchList_empty] using ih ∅ (by simp) (by simp)

theorem batches_value (g : DAG) (s : View) (bound : ∀ i ∈ s, i < Q+2) :
    batches (dagCode Q g) (viewCode s) = batchList g s := by
  rw [batches, viewRead_value, Finset.length_sort, walkBatches_value g s _ bound le_rfl]

@[fun_prop] theorem walkBatches_time {dg : A → Word} {ids : A → List Nat} {n : A → Nat}
    (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime ids enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ walkBatches (dg x) (ids x) (n x)) enc
      (encList (encList encUnary)) := by
  have a := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have rows := mapWith (batchIds_time (hd.comp a)
    (priorIterate_time (hd.comp a) (hl.comp a) i)) id' (unary_range' hn)
  have ok := unary_lt' (.const 0) (length_list encUnary)
  exact (listReverse (encList encUnary)).comp ((ComputableInPolyTime.filter ok).comp rows)

@[fun_prop] theorem batches_time {dg sv : A → Word}
    (hd : ComputableInPolyTime dg enc encBits) (hs : ComputableInPolyTime sv enc encBits) :
    ComputableInPolyTime (fun a ↦ batches (dg a) (sv a)) enc (encList (encList encUnary)) :=
  walkBatches_time hd (viewRead_time hs) (length_list' (viewRead_time hs))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
