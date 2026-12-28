module

public import Proofs.BeeKEM.PPT.Frontier.TreeRounds
public import Proofs.BeeKEM.PPT.Frontier.InspectBatches

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

variable {V : Suite}

def payloads (N : Network (User M) V) (s : View) : List (List (Message (User M) V)) :=
  (batchList N.dag s).map (List.map N.msg)

theorem round_many (t : Tree (User M) V) (ms : List (Message (User M) V))
    (many : ms.length ≠ 1) : round t ms = Batch.merge t ms := by
  match ms with
  | [_] => contradiction
  | [] | _ :: _ :: _ => rfl

theorem last_round (N : Network (User M) V) (s : View) (closed : N.dag.Closed s)
    (hs : s.Nonempty) :
    round (N.materialize (N.dag.prior s)) (N.payload s) = N.materialize s := by
  by_cases eq : s = N.dag.atEvent (s.max' hs)
  · have single := (batch_singleton_iff closed (s.max' hs)).mpr eq
    rw [Network.payload, single, List.map_singleton, round]
    conv => rhs; rw [Network.materialize, dite_eq_left hs, ite_eq_left eq]
  · have many : (N.payload s).length ≠ 1 := by
      intro len
      rw [Network.payload, List.length_map] at len
      obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp len
      have h := (batch_singleton_iff closed i).mp hi
      have e : s.max' hs = i := by
        subst s
        exact N.dag.max_event i hs
      exact eq (by rw [e]; exact h)
    rw [round_many _ _ many]
    conv => rhs; rw [Network.materialize, dite_eq_left hs, ite_eq_right eq]

theorem payloads_value (N : Network (User M) V) (s : View) (closed : N.dag.Closed s) :
    (payloads N s).foldl round (Tree.createGroup N.creator N.initial) = N.materialize s := by
  unfold payloads
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [batchList_step N.dag hs, List.map_append, List.foldl_append,
        ih _ (N.dag.prior_lt hs) (N.dag.prior_closed closed)]
      exact last_round N s closed hs
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, batchList_empty, Network.start]
      rfl

def rowFrom (msgs : Word) (ids : List Nat) : Word :=
  encList encBits (ids.map (get msgs))

def rowsFrom (msgs dg sv : Word) : List Word := (batches dg sv).map (rowFrom msgs)

theorem rowsFrom_value (W : Wire P) (z : Nat) {Q : Nat} (N : Network (User M) (P z)) (s : View)
    (bound : ∀ i ∈ s, i < Q+2) :
    rowsFrom (msgArray W z Q N) (dagCode Q N.dag) (viewCode s) =
      (payloads N s).map (wordsOf (msgCode W z)) := by
  rw [rowsFrom, batches_value N.dag s bound, payloads, List.map_map]
  apply List.map_congr_left
  intro ids h
  simp only [rowFrom, Function.comp_apply, wordsOf, List.map_map, Function.comp_def]
  apply congrArg (encList encBits)
  apply List.map_congr_left
  intro i hi
  exact get_msgArray W z Q N (bound i (batchList_mem h hi))

theorem rowFrom_time :
    ComputableInPolyTime (fun x : Word × List Nat ↦ rowFrom x.1 x.2)
      (encProd encBits (encList encUnary)) encBits := by
  have read := get_time (ComputableInPolyTime.fst encBits encUnary)
    (ComputableInPolyTime.snd encBits encUnary)
  exact (mapWith read (ComputableInPolyTime.fst encBits (encList encUnary))
    (ComputableInPolyTime.snd encBits (encList encUnary))).of_enc_eq fun _ ↦ rfl

theorem rowsFrom_time {msgs dg sv : A → Word} (hm : ComputableInPolyTime msgs enc encBits)
    (hd : ComputableInPolyTime dg enc encBits) (hs : ComputableInPolyTime sv enc encBits) :
    ComputableInPolyTime (fun a ↦ rowsFrom (msgs a) (dg a) (sv a)) enc (encList encBits) :=
  mapWith rowFrom_time hm (batches_time hd hs)

end TreeStack

def treeBuild (creator : Nat) (initial msgs dg sv : Word) : Word :=
  loop roll (treeCreate creator initial) (rowsFrom msgs dg sv)

theorem treeBuild_value (W : Wire P) (z : Nat) {Q : Nat} (N : Network (User M) (P z))
    (s : View) (closed : N.dag.Closed s) (bound : ∀ i ∈ s, i < Q+2) :
    treeBuild N.creator.val (W.pk z N.initial) (msgArray W z Q N) (dagCode Q N.dag)
      (viewCode s) = treeCode W z (N.materialize s) := by
  have base : Fits (Tree.createGroup N.creator N.initial) 0 := Fits.create _ _
  rw [treeBuild, treeCreate_value, rowsFrom_value W z N s bound,
    (rounds W z M).value base, payloads_value N s closed]

@[fun_prop] theorem treeBuild_time {creator : A → Nat} {initial msgs dg sv : A → Word}
    (hc : ComputableInPolyTime creator enc encUnary)
    (hi : ComputableInPolyTime initial enc encBits)
    (hm : ComputableInPolyTime msgs enc encBits)
    (hd : ComputableInPolyTime dg enc encBits) (hs : ComputableInPolyTime sv enc encBits) :
    ComputableInPolyTime
      (fun a ↦ treeBuild (creator a) (initial a) (msgs a) (dg a) (sv a)) enc encBits :=
  loop_time (treeCreate_time hc hi) (rowsFrom_time hm hd hs) roll_time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
