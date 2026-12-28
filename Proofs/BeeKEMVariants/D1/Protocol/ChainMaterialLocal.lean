module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialChange

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

namespace Local

variable {c : Book M} {h : Header (Fin M)}

def record (p : Meta.Item M) : Meta.Item M :=
  match p with
  | .real h =>
    if h.refs.filterMap Sum.getRight? = [] then p else .real ⟨h.name,[]⟩
  | .aux _ => p

theorem record_id (p : Meta.Item M) : (record p).id = p.id := by
  cases p with
  | real h => rw [record]; split <;> rfl
  | aux _ => rfl

theorem keep (clean : Bare h) : record (.real h) = .real h := ite_eq_left clean

def pool (n : ℕ) (p : Meta.Item M) := ∃ u, Meta.pool tr n u ∧ record u = p

theorem consistent (last : n ≤ Q) : Directory.Archive.Consistent (pool tr n) := by
  rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ same
  rw [record_id,record_id] at same
  exact congrArg record (Material.consistent tr last hu hv same)

theorem earlier (last : n ≤ Q) (hi : i ∈ (tr.base n).state.hist.seen) :
    ∀ p ∈ (record (item tr i)).refs, ∃ j ∈ (tr.base n).state.hist.dag.past i,
      p = Sum.inl (address (tr.base n).state j) := by
  obtain ⟨b,r,e,src⟩ := Home.origin tr n last hi
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  rw [emitted tr src,← Meta.causal_stable tr pub src.before last,src.rank,record]
  split
  · rename_i clean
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
  intro p hp
  cases hp

structure Good (n : ℕ) (s : View) (c : Book M) : Prop where
  valid : c.Valid
  source : Directory.Archive.Origin (pool tr n) c
  ready : AllReady c
  known : ∀ key, Known c.cache key ↔ contains tr n s key

theorem initial (n : ℕ) : Good tr n ∅ (Directory.Archive.empty M Unit) := by
  refine ⟨Directory.Archive.valid_empty ..,Directory.Archive.origin_empty _,
    fun _ _ h ↦ by contradiction,?_⟩
  intro k
  have none : (Directory.Archive.empty M Unit).cache k = none := rfl
  simp [Known,none,contains]

theorem add (last : n ≤ Q) (old : Good tr n s c)
    (hi : i ∈ (tr.base n).state.hist.seen) (full : (tr.base n).state.hist.dag.past i ⊆ s) :
    let y := c.dispatch (record (item tr i))
    y.success = true ∧ Good tr n (insert i s) y.state := by
  obtain ⟨issued,name⟩ := issued tr last hi
  have src : pool tr n (record (item tr i)) := ⟨_,issued,rfl⟩
  have next := Directory.Archive.dispatch_spec old.valid old.source (consistent tr last) src
  have yes := next.ready.mpr (by
    intro p hp
    obtain ⟨j,prior,eq⟩ := earlier tr last hi p hp
    exact (old.known _).mpr ⟨j,full prior,eq⟩)
  have eq := next.meaning
  rw [ite_eq_left yes] at eq
  refine ⟨yes,next.valid,@next.origin,released old.valid old.ready _ yes,?_⟩
  intro key
  rw [← (receive_iff.mp eq.symm).2,store_iff,old.known,record_id,name]
  simp only [contains,Finset.exists_mem_insert]

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
