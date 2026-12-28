module

public import Proofs.BeeKEMVariants.D1.Tables.RosterBatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

variable {t : View} {is : List Nat} {a : Item M} {k : Key M}

inductive Chain (g : Variants.C1.History (Fin M)) : View → List Nat → View → Prop where
  | done (s : View) : Chain g s [] s
  | next {s t : View} {i : Nat} {is : List Nat} (sub : s ⊆ g.seen) (hc : g.dag.Closed s)
      (known : i ∈ g.seen) (hi : i ∉ s) (ready : g.dag.past i ⊆ s)
      (tail : Chain g (insert i s) is t) : Chain g s (i::is) t

theorem chain_of_order (sub : t ⊆ g.seen) (endClosed : g.dag.Closed t) (hc : g.dag.Closed s)
    (ord : is.Pairwise (fun a b ↦ b ∉ g.dag.past a)) (nd : is.Nodup)
    (new : ∀ i ∈ is, i ∉ s) (parts : s ∪ is.toFinset = t) : Chain g s is t := by
  induction is generalizing s with
  | nil =>
    have eq : s = t := by simpa using parts
    rw [eq]
    exact .done _
  | cons i is ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp nd
    have old : s ⊆ t := parts ▸ Finset.subset_union_left
    have hit : i ∈ t := by rw [← parts]; simp
    have ready : g.dag.past i ⊆ s := by
      intro j hj
      have mem := endClosed i hit hj
      rw [← parts,Finset.mem_union,List.mem_toFinset,List.mem_cons] at mem
      rcases mem with seen | rfl | later
      · exact seen
      · exact False.elim ((Nat.lt_irrefl _) (g.dag.ranked hj))
      exact False.elim (first j later hj)
    refine .next (old.trans sub) hc (sub hit) (new i (by simp)) ready (ih ?_ rest nodup ?_ ?_)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | seen
      · exact ready.trans (Finset.subset_insert _ _)
      exact (hc j seen).trans (Finset.subset_insert _ _)
    · intro j mem old
      rcases Finset.mem_insert.mp old with rfl | seen
      · exact absent mem
      exact new _ (List.mem_cons_of_mem _ mem) seen
    rw [← parts,List.toFinset_cons,Finset.union_insert,Finset.insert_union]

def missing (s t : View) : List Nat := (t \ s).sort

theorem chain_missing (sub : t ⊆ g.seen) (endClosed : g.dag.Closed t)
    (hc : g.dag.Closed s) (incl : s ⊆ t) : Chain g s (missing s t) t := by
  have order := Boundary.Topo.sorted g.dag (t \ s)
  apply chain_of_order sub endClosed hc order.order order.nodup
  · intro i hi
    exact (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hi)).2
  rw [order.listed]
  ext j
  simp only [Finset.mem_union,Finset.mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun m ↦ incl m) And.left,
    fun h ↦ or_iff_not_imp_left.mpr fun miss ↦ ⟨h,miss⟩⟩

def packets (g : Variants.C1.History (Fin M)) (is : List Nat) :=
  is.map (incoming g)

theorem Chain.metadata (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx) :
    let as := packets g is
    as.foldl rekey (last g s) = last g t ∧
      as.foldl recount (drops g s) = drops g t ∧
      Range.Index.Represents g.dag g.event t (as.foldl advance idx) := by
  induction chain generalizing idx with
  | done => exact ⟨rfl,rfl,rep⟩
  | next sub hc known hi ready _ ih =>
    have out := arrival rep sub hc known hi ready
    simp only [packets,List.map_cons,List.foldl_cons,out.addr,out.count]
    exact ih out.index

theorem Chain.key_iff (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx) (k : Key M) :
    let b := prepare idx (drops g s) (packets g is)
    k ∈ rows g t ↔ k ∈ rows g s ∧ b.allows k ∨ k ∈ b.fresh := by
  induction chain generalizing idx with
  | done s =>
    simp [packets,prepare,Batch.allows,rep.count]
    intro mem
    exact ((rows_mem k).mp mem).2.symm.trans_le (tau_le ..)
  | @next s t i is sub hc known hi ready _ ih =>
    have out := arrival rep sub hc known hi ready
    have tail := ih out.index
    simp only [packets,List.map_cons,prepare,out.count,Batch.allow_prepend,Batch.fresh_prepend]
    simp only [packets] at tail
    rw [tail,one_key rep hc hi ready]
    tauto

end BeeKEMVariants.Dynamic.HotRoster
