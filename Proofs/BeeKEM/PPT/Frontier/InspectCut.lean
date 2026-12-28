module

public import Proofs.BeeKEM.PPT.Frontier.InspectCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

def inView (v : Word) (i : Nat) : Bool := (viewRead v).any fun j ↦ decide (j = i)

theorem inView_iff (s : View) (i : Nat) : inView (viewCode s) i = true ↔ i ∈ s := by
  simp [inView, viewRead_value]

@[fun_prop] theorem inView_time {v : A → Word} {i : A → Nat}
    (hv : ComputableInPolyTime v enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ inView (v x) (i x)) enc encBool :=
  anyWith ((ComputableInPolyTime.snd encUnary encUnary).decide_eq'
    (ComputableInPolyTime.fst encUnary encUnary)) hi (viewRead_time hv)

def inPast (dg : Word) (i j : Nat) := inView (get dg j) i

theorem inPast_iff_lt (g : DAG) (i : Nat) {j : Nat} (hj : j < Q+2) :
    inPast (dagCode Q g) i j = true ↔ i ∈ g.past j := by
  rw [inPast, get_dagCode_of_lt g hj, inView_iff]

theorem inPast_iff (h : DagBound Q g) (i j : Nat) :
    inPast (dagCode Q g) i j = true ↔ i ∈ g.past j := by
  rw [inPast, get_dagCode h, inView_iff]

@[fun_prop] theorem inPast_time {dg : A → Word} {i j : A → Nat}
    (hd : ComputableInPolyTime dg enc encBits) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x ↦ inPast (dg x) (i x) (j x)) enc encBool :=
  inView_time (get_time hd hj) hi

theorem filter_sorted_view (s : View) (p : Nat → Bool) (S : View)
    (hit : ∀ i, i ∈ S ↔ i ∈ s ∧ p i = true) :
    s.sort.filter p = S.sort := by
  have eq : (s.sort.filter p).toFinset = S := by
    ext i
    rw [List.mem_toFinset, List.mem_filter, Finset.mem_sort, hit]
  have sorted := (List.toFinset_sort (· ≤ ·) ((s.sort_nodup _).filter p)).2
    ((s.pairwise_sort _).filter p)
  rw [eq] at sorted
  exact sorted.symm

def cutPass (dg : Word) (ids : List Nat) (k : Nat) : Bool :=
  ids.all fun i ↦ ids.all fun j ↦ if i < k ∧ k ≤ j then inPast dg i j else true

def maxCut (dg : Word) (ids : List Nat) : Nat :=
  let possible := ids.filter (cutPass dg ids)
  possible.getD (possible.length - 1) 0

def priorIds (dg : Word) (ids : List Nat) : List Nat :=
  ids.filter fun i ↦ decide (i < maxCut dg ids)

def batchIds (dg : Word) (ids : List Nat) : List Nat :=
  ids.filter fun i ↦ decide (maxCut dg ids ≤ i)

theorem cutPass_value (g : DAG) (s : View) (bound : ∀ i ∈ s, i < Q + 2) (k : Nat) :
    cutPass (dagCode Q g) s.sort k = true ↔
      ∀ i ∈ s, ∀ j ∈ s, i < k → k ≤ j → i ∈ g.past j := by
  simp only [cutPass, List.all_eq_true, Finset.mem_sort]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦
    forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  split
  · rename_i h
    rw [inPast_iff_lt g i (bound j hj)]
    exact ⟨fun hp _ _ ↦ hp, fun hp ↦ hp h.1 h.2⟩
  · rename_i h
    exact ⟨fun _ hi hj ↦ (h ⟨hi,hj⟩).elim, fun _ ↦ rfl⟩

theorem maxCut_value (g : DAG) (s : View) (bound : ∀ i ∈ s, i < Q + 2) :
    maxCut (dagCode Q g) s.sort = g.cut s := by
  have eq := filter_sorted_view s (cutPass (dagCode Q g) s.sort) (g.cuts s) fun i ↦ by
    rw [DAG.cuts, Finset.mem_filter, cutPass_value g s bound]
  simp only [maxCut, eq, DAG.cut]
  split
  · rename_i hs
    have len := Finset.card_pos.mpr (g.has_cut hs)
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.sub_lt len Nat.zero_lt_one),
      Finset.sorted_last_eq_max']
  · rename_i hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [DAG.cuts]

theorem priorIds_value (g : DAG) (s : View) (bound : ∀ i ∈ s, i < Q + 2) :
    priorIds (dagCode Q g) s.sort = (g.prior s).sort := by
  unfold priorIds
  apply filter_sorted_view
  intro i
  rw [DAG.prior, Finset.mem_filter, maxCut_value g s bound, decide_eq_true_eq]

theorem batchIds_value (g : DAG) (s : View) (bound : ∀ i ∈ s, i < Q + 2) :
    batchIds (dagCode Q g) s.sort = (g.batch s).sort := by
  unfold batchIds
  apply filter_sorted_view
  intro i
  rw [DAG.batch, Finset.mem_filter, maxCut_value g s bound, decide_eq_true_eq]

variable {dg : A → Word} {ids : A → List Nat} {k : A → Nat}

@[fun_prop] theorem cutPass_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime ids enc (encList encUnary))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x ↦ cutPass (dg x) (ids x) (k x)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encUnary
  have b := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have i := (ComputableInPolyTime.snd enc encUnary).comp b
  have j := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have root := a.comp b
  have mark := hk.comp root
  have ok := (decide_and (unary_lt' i mark) (unary_le' mark j)).ite_decide
    (inPast_time (hd.comp root) i j) (.const true)
  exact allWith (allWith ok id' (hl.comp a)) id' hl

@[fun_prop] theorem maxCut_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime ids enc (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ maxCut (dg x) (ids x)) enc encUnary := by
  have a := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have poss := filterWith (cutPass_time (hd.comp a) (hl.comp a) i) id' hl
  exact listGetDWithInput poss (unary_sub' (length_list' poss) (.const 1)) 0

@[fun_prop] theorem priorIds_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime ids enc (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ priorIds (dg x) (ids x)) enc (encList encUnary) :=
  filterWith (unary_lt' (ComputableInPolyTime.snd encUnary encUnary)
    (ComputableInPolyTime.fst encUnary encUnary)) (maxCut_time hd hl) hl

@[fun_prop] theorem batchIds_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime ids enc (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ batchIds (dg x) (ids x)) enc (encList encUnary) :=
  filterWith (unary_le' (ComputableInPolyTime.fst encUnary encUnary)
    (ComputableInPolyTime.snd encUnary encUnary)) (maxCut_time hd hl) hl

theorem prior_subset (dg : Word) (ids : List Nat) (n : Nat) :
    ((priorIds dg)^[n] ids).Sublist ids := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist.trans ih

@[fun_prop] theorem priorIterate_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime ids enc (encList encUnary))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x ↦ (priorIds (dg x))^[k x] (ids x)) enc (encList encUnary) :=
  iterateWith (step := priorIds) hd hk hl
    (priorIds_time (ComputableInPolyTime.fst encBits (encList encUnary))
      (ComputableInPolyTime.snd encBits (encList encUnary)))
    hl.polyBounded_length (fun _ _ _ ↦ length_encList_sublist encUnary (prior_subset _ _ _))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
