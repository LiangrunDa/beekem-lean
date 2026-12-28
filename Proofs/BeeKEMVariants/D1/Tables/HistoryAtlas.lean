module

public import Proofs.BeeKEMVariants.D1.Tables.HistorySource

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

def gather (span : V → View) : List V → View
  | [] => ∅
  | x::xs => span x ∪ gather span xs

theorem mem_gather {span : V → View} {xs : List V} {i : Nat} :
    i ∈ gather span xs ↔ ∃ v ∈ xs, i ∈ span v := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih => simp [gather,ih]

structure Atlas (d : DAG) (G : Graph V) where
  label : V → Option Nat
  span : V → View
  injective : ∀ {v w i}, label v = some i → label w = some i → v = w
  real : ∀ {v i}, label v = some i →
    span v = d.atEvent i ∧ gather span (G.refs v) = d.past i
  aux : ∀ {v}, label v = none → span v = gather span (G.refs v)

variable {G : Graph V} {d : DAG} {A : Atlas d G} {v w : V}
    {s : View} {done finish : V → Bool} {xs : List V}

theorem Atlas.less (A : Atlas d G) (edge : Edge G v w) : A.span v ⊆ A.span w := by
  have sub : A.span v ⊆ gather A.span (G.refs w) :=
    fun _ h ↦ mem_gather.mpr ⟨v,edge,h⟩
  cases h : A.label w with
  | none => rw [A.aux h]; exact sub
  | some i =>
    rw [(A.real h).2] at sub
    rw [(A.real h).1,DAG.atEvent]
    exact sub.trans (Finset.subset_insert _ _)

theorem Atlas.monotone (A : Atlas d G) (path : Under G v w) : A.span v ⊆ A.span w := by
  induction path with
  | refl => exact Finset.Subset.refl _
  | tail _ direct ih => exact ih.trans (A.less direct)

structure Processed (A : Atlas d G) (done : V → Bool) (s : View) : Prop where
  cover : ∀ v, done v = true → A.span v ⊆ s
  old : ∀ v i, A.label v = some i → i ∈ s → done v = true

theorem Processed.empty (A : Atlas d G) : Processed A (fun _ ↦ false) ∅ :=
  ⟨fun _ hit ↦ by contradiction,fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

theorem Processed.prior (ok : Processed A done s)
    (ready : ∀ u ∈ G.refs v, done u = true) : gather A.span (G.refs v) ⊆ s := by
  intro i hi
  obtain ⟨u,hu,mem⟩ := mem_gather.mp hi
  exact ok.cover u (ready _ hu) mem

variable [DecidableEq V]

theorem Processed.hidden (ok : Processed A done s) (ready : ∀ u ∈ G.refs v, done u = true)
    (off : A.label v = none) : Processed A (marked done v) s := by
  refine ⟨?_,fun u i h mem ↦ (marked_iff ..).mpr (.inl (ok.old u i h mem))⟩
  intro u hu
  rcases (marked_iff ..).mp hu with old | rfl
  · exact ok.cover _ old
  rw [A.aux off]
  exact ok.prior ready

theorem Processed.event (ok : Processed A done s) (ready : ∀ u ∈ G.refs v, done u = true)
    {i : Nat} (hit : A.label v = some i) :
    d.past i ⊆ s ∧ Processed A (marked done v) (insert i s) := by
  have past := ok.prior ready
  rw [(A.real hit).2] at past
  refine ⟨past,?_,?_⟩
  · intro u hu
    rcases (marked_iff ..).mp hu with old | rfl
    · exact (ok.cover _ old).trans (Finset.subset_insert _ _)
    rw [(A.real hit).1,DAG.atEvent]
    exact Finset.insert_subset_insert i past
  intro u j name mem
  rcases Finset.mem_insert.mp mem with rfl | old
  · exact (marked_iff ..).mpr (.inr (A.injective name hit))
  exact (marked_iff ..).mpr (.inl (ok.old _ _ name old))

theorem Adds.order (a : Adds G done xs finish) (ok : Processed A done s) :
    let ids := xs.filterMap A.label
    Processed A finish (s ∪ ids.toFinset) ∧ ids.Nodup ∧
      (∀ j ∈ ids, j ∉ s) ∧ ids.Pairwise (fun i j ↦ j ∉ d.past i) := by
  induction a generalizing s with
  | nil => simpa using ok
  | @cons done finish v xs fresh ready _ ih =>
    cases hit : A.label v with
    | none =>
      simp only [List.filterMap_cons,hit]
      exact ih (ok.hidden ready hit)
    | some i =>
      obtain ⟨prior,after⟩ := ok.event ready hit
      obtain ⟨result,nd,out,ord⟩ := ih after
      have no : i ∉ s := fun h ↦ Bool.noConfusion (fresh.symm.trans (ok.old v i hit h))
      simp only [List.filterMap_cons,hit,List.toFinset_cons,Finset.union_insert,
        List.nodup_cons,List.pairwise_cons]
      rw [Finset.insert_union] at result
      refine ⟨result,⟨fun h ↦ out _ h (Finset.mem_insert_self ..),nd⟩,?_,?_,ord⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · exact no
        exact fun h' ↦ out _ h (Finset.mem_insert_of_mem h')
      exact fun _ hj h ↦ out _ hj (Finset.mem_insert_of_mem (prior h))

variable {P : Type} {D : Source V P} {root : V} {z : Result V}

theorem Exact.topological (run : Exact D G done root z) (ok : Processed A done s) :
    let ids := z.order.filterMap A.label
    Boundary.Topo d (A.span root \ s) ids ∧
      Processed A z.done (s ∪ A.span root) := by
  let ids := z.order.filterMap A.label
  obtain ⟨after,nd,out,order⟩ := run.schedule.order ok
  have sub : ids.toFinset ⊆ A.span root := by
    intro i hi
    obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hi)
    apply A.monotone (run.scope p mem)
    rw [(A.real eq).1,DAG.atEvent]
    exact Finset.mem_insert_self ..
  have right : A.span root ⊆ s ∪ ids.toFinset := after.cover root run.obtained
  have eq : s ∪ A.span root = s ∪ ids.toFinset :=
    Finset.Subset.antisymm (Finset.union_subset Finset.subset_union_left right)
      (Finset.union_subset_union_right sub)
  refine ⟨⟨?_,nd,order⟩,eq.symm ▸ after⟩
  ext i
  rw [Finset.mem_sdiff]
  exact ⟨fun h ↦ ⟨sub h,out _ (List.mem_toFinset.mp h)⟩,
    fun h ↦ (Finset.mem_union.mp (right h.1)).resolve_left h.2⟩

theorem Exact.needed (run : Exact D G done root z) (ok : Processed A done s) :
    (z.order.filterMap A.label).length = (A.span root \ s).card := by
  have top := (run.topological ok).1
  rw [← top.listed,List.toFinset_card_of_nodup top.nodup]

end BeeKEMVariants.Dynamic.HistoryPull
