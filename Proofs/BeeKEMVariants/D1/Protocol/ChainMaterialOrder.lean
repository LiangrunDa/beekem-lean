module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterial

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

theorem sorted (sub : s ⊆ u) (earlier : ∀ i ∈ s, ∀ j ∈ u \ s, i < j) :
    u.sort = s.sort ++ (u \ s).sort := by
  have nd : (s.sort ++ (u \ s).sort).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup ..,Finset.sort_nodup ..,?_⟩
    intro i hi j hj eq
    subst j
    rw [Finset.mem_sort] at hi hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  have set : (s.sort ++ (u \ s).sort).toFinset = u := by
    rw [List.toFinset_append,Finset.sort_toFinset,Finset.sort_toFinset,Finset.union_comm,
      Finset.sdiff_union_of_subset sub]
  have eq := List.toFinset_sort (· ≤ ·) nd
  rw [set] at eq
  apply eq.mpr
  rw [List.pairwise_append]
  refine ⟨Finset.pairwise_sort ..,Finset.pairwise_sort ..,?_⟩
  intro i hi j hj
  exact (earlier i ((Finset.mem_sort _).mp hi) j ((Finset.mem_sort _).mp hj)).le
theorem Linear.sorted (line : Linear g) (sub : s ⊆ u) (known : u ⊆ g.seen)
    (closed : g.dag.Closed s) :
    u.sort = s.sort ++ (u \ s).sort := by
  apply ChainMaterial.sorted sub
  intro i hi j hj
  obtain ⟨old,out⟩ := Finset.mem_sdiff.mp hj
  rcases lt_trichotomy i j with lt | eq | gt
  · exact lt
  · exact (out (eq ▸ hi)).elim
  exact (out (closed _ hi (line (known old) (known (sub hi)) gt))).elim

theorem Linear.equal (line : Linear g) (known : i ∈ g.seen)
    (fresh : i ∉ g.inbox x) (full : g.dag.past i ⊆ g.inbox x) :
    g.inbox x = g.dag.past i := by
  refine Finset.Subset.antisymm ?_ full
  intro j hj
  rcases lt_trichotomy j i with lt | eq | gt
  · exact line (g.sub x hj) known lt
  · exact (fresh (eq ▸ hj)).elim
  exact (fresh (g.localClosed x j hj (line known (g.sub x hj) gt))).elim

def item (i : ℕ) : Meta.Item M :=
  let result : Option (Header (Fin M)) := do
    let b ← Birth.lookup tr.flags i
    let e ← (tr.idx b).event (tr.cmd b)
    pure (Meta.causal tr b e)
  .real (result.getD ⟨(tr.anchor,0),[]⟩)

def list (s : View) := s.sort.map (item tr)

theorem emitted (src : Home.Origin tr n i b r e) :
    item tr i = .real (Meta.causal tr b e) := by
  have sent := Stage.Index.event_iff.mpr src.actual
  simp only [item,src.lookup,Option.bind_eq_bind,Option.bind_some,sent,Option.pure_def,
    Option.getD_some]
theorem issued (last : n ≤ Q) (hi : i ∈ (tr.base n).state.hist.seen) :
    Meta.pool tr n (item tr i) ∧ (item tr i).id = .inl (address (tr.base n).state i) := by
  obtain ⟨b,r,e,src⟩ := Home.origin tr n last hi
  have pub := Stage.Index.event_iff.mpr src.actual
  rw [emitted tr src,← Meta.causal_stable tr pub src.before last,src.rank]
  exact ⟨.main (D1Paid.issued_archive tr pub src.before last),rfl⟩

theorem earlier (all : Direct tr n) (last : n ≤ Q) (hi : i ∈ (tr.base n).state.hist.seen) :
    ∀ p ∈ (item tr i).refs, ∃ j ∈ (tr.base n).state.hist.dag.past i,
      p = Sum.inl (address (tr.base n).state j) := by
  obtain ⟨b,r,e,src⟩ := Home.origin tr n last hi
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  have clean := all _ src.before e pub
  unfold Bare at clean
  rw [emitted tr src,← Meta.causal_stable tr pub src.before last,src.rank]
  rw [← Meta.causal_stable tr pub src.before last] at clean
  have old := (D1Paid.material tr last).origins _ (D1Paid.issued_archive tr pub src.before last)
  intro p hp
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp hp
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp m
  cases k with
  | real j => exact ⟨j,old.real j mem,rfl⟩
  | note l =>
    have impossible : l ∈ (header (address (tr.base n).state) (Meta.original tr b e)).refs.filterMap
        Sum.getRight? := List.mem_filterMap.mpr ⟨_,List.mem_map_of_mem
          (f := link (address (tr.base n).state)) mem,rfl⟩
    rw [clean] at impossible
    contradiction
theorem push (later : ∀ j ∈ s, j < i) :
    list tr (insert i s) = list tr s ++ [item tr i] := by
  have round : insert i s \ s = {i} := by
    ext j
    simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
    exact ⟨fun h ↦ h.1.resolve_right h.2,fun eq ↦
      ⟨.inl eq,fun h ↦ (later j h).ne eq⟩⟩
  have eq := sorted (Finset.subset_insert i s) (by
    rw [round]
    intro k mem j hit
    rw [Finset.mem_singleton] at hit
    exact hit.symm ▸ later k mem)
  rw [list,eq,round,Finset.sort_singleton,List.map_append]
  rfl
end Proofs.BeeKEM.Variants.C1.ChainMaterial
