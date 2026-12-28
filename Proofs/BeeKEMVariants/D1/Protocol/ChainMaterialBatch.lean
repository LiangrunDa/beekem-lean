module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialLocal

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

namespace Local

variable {c : Book M} {h : Header (Fin M)}

theorem expand (last : n ≤ Q) (old : Good tr n s c)
    (known : u ⊆ (tr.base n).state.hist.seen)
    (cut : ∀ i ∈ u, (tr.base n).state.hist.dag.past i ⊆ u ∪ s) :
    let ps := (list tr u).map record
    let next := ps.foldl advance c
    (c.applyAll ps).1 = some next ∧ Good tr n (u ∪ s) next := by
  induction u using Finset.induction_on_max with
  | empty =>
    simp only [list,Finset.sort_empty,List.map_nil,List.foldl_nil,Finset.empty_union]
    exact ⟨rfl,old⟩
  | insert a u greater ih =>
    have mem := Finset.mem_insert_self a u
    have sub := (Finset.subset_insert a u).trans known
    have prev : ∀ i ∈ u, (tr.base n).state.hist.dag.past i ⊆ u ∪ s := by
      intro i hi j hj
      have lt := (tr.base n).state.hist.dag.ranked hj
      have got := cut i (Finset.mem_insert_of_mem hi) hj
      rw [Finset.insert_union] at got
      exact (Finset.mem_insert.mp got).resolve_left (lt.trans (greater i hi)).ne
    have full : (tr.base n).state.hist.dag.past a ⊆ u ∪ s := by
      intro j hj
      have got := cut a mem hj
      rw [Finset.insert_union] at got
      exact (Finset.mem_insert.mp got).resolve_left ((tr.base n).state.hist.dag.ranked hj).ne
    obtain ⟨done,valid⟩ := ih sub prev
    obtain ⟨yes,next⟩ := add tr last valid (known mem) full
    dsimp only
    rw [push tr greater,List.map_append,List.map_cons,List.map_nil,List.foldl_append,
      Finset.insert_union,concat,done,Option.bind_some,Directory.Archive.applyAll,
      ite_eq_left yes]
    exact ⟨rfl,next⟩

def batch (q : Fin Q) (x : Fin M) := (incoming tr q x).map record

def queue (j : ℕ) (x : Fin M) :=
  ((List.finRange Q).take j).flatMap fun q ↦ batch tr q x

def cache (j : ℕ) (x : Fin M) :=
  (queue tr j x).foldl advance (Directory.Archive.empty M Unit)

def store (j : ℕ) (x : Fin M) :=
  (queue tr j x).foldl pushOne (empty M)

theorem append (q : Fin Q) (x : Fin M) :
    queue tr (q.val+1) x = queue tr q.val x ++ batch tr q x := by
  rw [queue,Home.segment,List.flatMap_append,queue,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]

theorem start (x : Fin M) : store tr 0 x = empty M := by simp [store,queue]

theorem layout (j : ℕ) (x : Fin M) :
    Directory.Depot.Layout (cache tr j x) (store tr j x) :=
  fold (Directory.Archive.valid_empty _ _) (Directory.Depot.initial _ _ _) _

theorem extend (last : n ≤ Q) (lt : q.val < n)
    (old : Good tr n ((tr.base q.val).state.hist.inbox x) (cache tr q.val x)) :
    ((cache tr q.val x).applyAll (batch tr q x)).1 = some (cache tr (q.val+1) x) ∧
      Good tr n ((tr.base (q.val+1)).state.hist.inbox x) (cache tr (q.val+1) x) := by
  have up := (Home.progress tr (Nat.le_succ _) q.isLt).hist
  have far := (Home.progress tr (show q.val+1 ≤ n from lt) last).hist
  have sub := ((tr.base (q.val+1)).state.hist.sub x).trans far.seen
  have eq : fresh tr q x ∪ (tr.base q.val).state.hist.inbox x =
      (tr.base (q.val+1)).state.hist.inbox x :=
    Finset.sdiff_union_of_subset (up.inbox x)
  have access : fresh tr q x ⊆ (tr.base (q.val+1)).state.hist.inbox x :=
    Finset.sdiff_subset
  have ok := expand tr last old (access.trans sub) (by
    intro i hi
    rw [eq,far.past i ((tr.base (q.val+1)).state.hist.sub x (access hi))]
    exact (tr.base (q.val+1)).state.hist.localClosed x i (access hi))
  rw [eq] at ok
  simp only [cache,append,List.foldl_append]
  exact ok

theorem good (last : n ≤ Q) (le : j ≤ n) (x : Fin M) :
    Good tr n ((tr.base j).state.hist.inbox x) (cache tr j x) := by
  induction j with
  | zero =>
    rw [Trace.base,tr.start]
    simp only [cache,queue,List.take_zero,List.flatMap_nil,List.foldl_nil]
    exact initial tr n
  | succ m ih =>
    let q : Fin Q := ⟨m,le.trans last⟩
    have lt : q.val < n := le
    exact (extend tr last lt (ih lt.le)).2

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
