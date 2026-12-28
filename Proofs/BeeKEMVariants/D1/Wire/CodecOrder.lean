module

public import Proofs.BeeKEMVariants.D1.Wire.CodecPatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Heap

theorem lastRow (s : Finset ℕ) (z : ℕ) (hz : ∀ i ∈ s, i < z) :
    (insert z s).sort (· ≤ ·) = s.sort (· ≤ ·) ++ [z] := by
  have sorted : (s.sort (· ≤ ·) ++ [z]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨s.sortedLT_sort.pairwise,by simp,?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hj]
    exact hz _ (by simpa only [Finset.mem_sort] using hi)
  have eq := sorted.sortedLT.sort_toFinset
  rw [List.toFinset_append,Finset.sort_toFinset,List.toFinset_cons,List.toFinset_nil,
    Finset.union_comm] at eq
  simpa only [Finset.empty_union,Finset.insert_union] using eq

theorem above {i x : ℕ} (hi : i ∈ path x) : i ≤ x/2 := by
  rw [path] at hi
  split at hi
  · rcases Finset.mem_insert.mp hi with h | h
    · exact h.le
    · exact (path_lt h).2.le
  simp at hi

def nextAt (x z : ℕ) := if x/2=z then z else x

theorem descend (x y z : ℕ) (hz : z = max (x/2) (y/2)) (pos : 0 < z) :
    let s := path (nextAt x z) ∪ path (nextAt y z)
    path x ∪ path y = insert z s ∧ ∀ i ∈ s, i < z := by
  have lt (a : ℕ) (ha : a/2 ≤ z) (i : ℕ) (hi : i ∈ path (nextAt a z)) : i < z := by
    unfold nextAt at hi
    split at hi
    · exact (path_lt hi).2
    have := above hi
    omega
  refine ⟨?_,fun i hi ↦ (Finset.mem_union.mp hi).elim (lt x (by omega) i) (lt y (by omega) i)⟩
  unfold nextAt
  split_ifs with hx hy hy
  · rw [parent_step (v := x) (by omega),parent_step (v := y) (by omega),hx,hy]
    ext i
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto
  · rw [parent_step (v := x) (by omega),hx,Finset.insert_union]
  · rw [parent_step (v := y) (by omega),hy,Finset.union_insert]
  omega

def climb (x y : ℕ) (t : List ℕ) : Meter (List ℕ) :=
  let z := max (x/2) (y/2)
  if 0 < z then
    let r := climb (nextAt x z) (nextAt y z) (z::t)
    ⟨r.val,r.ticks+22⟩
  else ⟨t,8⟩
termination_by x+y
decreasing_by
  unfold nextAt
  split_ifs <;> omega

theorem climb_spec (x y : ℕ) (t : List ℕ) :
    (climb x y t).val = (path x ∪ path y).sort (· ≤ ·) ++ t ∧
    (climb x y t).ticks = 22*(path x ∪ path y).card+8 := by
  rw [climb]
  dsimp only
  split
  · rename_i pos
    obtain ⟨eq,lt⟩ := descend x y _ rfl pos
    have ih := climb_spec (nextAt x (max (x/2) (y/2))) (nextAt y (max (x/2) (y/2)))
      (max (x/2) (y/2) :: t)
    rw [eq,lastRow _ _ lt,Finset.card_insert_of_notMem (fun h ↦ (lt _ h).false)]
    simp only [ih.1,ih.2,List.append_assoc,List.cons_append,List.nil_append,true_and]
    omega
  · have nil (i : ℕ) (small : i < 2) : path i = ∅ := by
      rw [path]
      split <;> first | omega | rfl
    rw [nil x (by omega),nil y (by omega)]
    simp
termination_by x+y
decreasing_by
  unfold nextAt
  split_ifs <;> omega

def allRows : ℕ → List ℕ → Meter (List ℕ)
  | 0,t => ⟨t,1⟩
  | k+1,t =>
    let r := allRows k ((k+1)::t)
    ⟨r.val,r.ticks+6⟩

theorem allRows_spec (k : ℕ) (t : List ℕ) :
    (allRows k t).val = (parents (k+1)).sort (· ≤ ·) ++ t ∧
    (allRows k t).ticks = 6*k+1 := by
  induction k generalizing t with
  | zero => simp [allRows,parents]
  | succ k ih =>
    have eq : parents (k+1+1) = insert (k+1) (parents (k+1)) := by
      ext i
      simp only [parents,Finset.mem_Ico,Finset.mem_insert]
      omega
    have lt : ∀ i ∈ parents (k+1), i < k+1 := fun _ h ↦ (Finset.mem_Ico.mp h).2
    rw [eq,lastRow _ _ lt,allRows]
    have h := ih ((k+1)::t)
    simp only [h.1,h.2,List.append_assoc,List.cons_append,List.nil_append,true_and]
    omega

theorem cut (n v : ℕ) (ok : v < 2*(n+1)) :
    removePath (n+1) v = path (nextAt v n) ∪ path n := by
  rw [removePath,Nat.add_sub_cancel]
  have sub : path n ⊆ parents n := by
    intro i hi
    exact Finset.mem_Ico.mpr (path_lt hi)
  rw [nextAt]
  split
  · rename_i eq
    by_cases hn : 0 < n
    · rw [parent_step (v := v) (by omega),eq]
      ext i
      simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_insert]
      grind [show n ∉ parents n by simp [parents]]
    have small (i : ℕ) (hi : i < 2) : path i = ∅ := by
      rw [path]
      split <;> first | omega | rfl
    rw [small n (by omega),small v (by omega)]
    simp
  · exact Finset.inter_eq_left.mpr (Finset.union_subset (path_parents (by omega)) sub)

variable {U : Type}

def admissible (n : ℕ) : Meta.Edit U → Prop
  | .inl (.shrink v) => v < 2*(n+1)
  | _ => True

def ordered (n : ℕ) : Meta.Edit U → Meter (List ℕ)
  | .inl .keep => ⟨[],3⟩
  | .inl .grow =>
    let w := climb (2*(n-1)+1) 0 []
    ⟨w.val,w.ticks+8⟩
  | .inl (.replace v) =>
    let w := climb v 0 []
    ⟨w.val,w.ticks+4⟩
  | .inl (.shrink v) =>
    let w := climb (nextAt v n) n []
    ⟨w.val,w.ticks+8⟩
  | .inr _ =>
    let w := allRows (n-1) []
    ⟨w.val,w.ticks+4⟩

theorem ordered_spec {n : ℕ} {e : Meta.Edit U} (ok : admissible n e) :
    (ordered n e).val = (Meta.dirtyFor n e).sort (· ≤ ·) ∧
    (ordered n e).ticks ≤ 22*((Meta.dirtyFor n e).card+1) := by
  have zero : path 0 = ∅ := by rw [path]; simp
  cases e with
  | inl c =>
    cases c with
    | keep => simp [ordered,Meta.dirtyFor]
    | grow =>
      have h := climb_spec (2*(n-1)+1) 0 []
      simp only [ordered,Meta.dirtyFor,h.1,h.2,zero,Finset.union_empty,List.append_nil,
        addPath,true_and]
      omega
    | replace v =>
      have h := climb_spec v 0 []
      simp only [ordered,Meta.dirtyFor,h.1,h.2,zero,Finset.union_empty,List.append_nil,true_and]
      omega
    | shrink v =>
      have h := climb_spec (nextAt v n) n []
      simp only [ordered,Meta.dirtyFor,h.1,h.2,List.append_nil,cut n v ok,true_and]
      omega
  | inr slots =>
    have h := allRows_spec (n-1) []
    have eq : parents (n-1+1) = parents n := by
      ext i
      simp only [parents,Finset.mem_Ico]
      omega
    simp only [ordered,Meta.dirtyFor,h.1,h.2,List.append_nil,eq,rebuild,true_and]
    omega

open Proofs.BeeKEM Stage

theorem admissible_edit {Q M : ℕ} {α β γ A : Type} (tr : Trace Q M α β γ A)
    {q : Fin Q} {a : Variants.C1.Event (Fin M)} (pub : tr.Posted q a) :
    admissible (tr.frame q).n (Meta.actionData tr q a) := by
  simp only [Meta.actionData,Meta.source,Trace.frame,Stage.Index.work,show _ = some a from pub,
    Stage.publish]
  cases src : sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author with
  | none => trivial
  | some v =>
    obtain ⟨_,_,_,permit⟩ := Stage.Index.origin pub
    have old := (tr.certified q).cat.get (x := a.author) (v := v) src
    have lega := (edit_ok q permit old).2
    dsimp only
    cases act : action (tr.idx q).state.hist v a with
    | keep | grow | replace => trivial
    | shrink i =>
      rw [act] at lega
      have hi : i < 2*v.n := (Finset.mem_Ico.mp lega).2
      change i < 2*(v.n-1+1)
      omega

end BeeKEMVariants.Dynamic.D1Wire.Codec
