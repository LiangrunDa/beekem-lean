module

public import Proofs.BeeKEMVariants.D1.Wire.PagedChecked

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

namespace TraceGate
open ScalarTransfer.KeyLaw UniformEntry Birth Head
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z i : ℕ} {q b : Fin Q} {a u : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {key : Code Word} {is : List ℕ} {vs : List (Gate.File M)}
    {X : Embedding.Draws S z (Q*(M+1))}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}

def scope (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  insert (tr.idx q).state.hist.rank (inbox tr q a)

def names (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (q : Fin Q) :=
  LocalName.address (Meta.afterState tr q)

def extended (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (W : Wire P) (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  Function.update (oldPackets (W.pk z) List.ofFn tr q a.author)
    (tr.idx q).state.hist.rank (represent (W.pk z) List.ofFn (tr.patch q))

theorem disjoint (pub : tr.Posted q a) : Set.InjOn (names tr q) ↑(scope tr q a) := by
  have sub : scope tr q a ⊆ (Meta.afterState tr q).hist.seen := by
    rw [Meta.history_eq tr pub]
    exact Finset.insert_subset_insert _ ((tr.idx q).state.hist.sub a.author)
  intro i hi j hj
  exact LocalName.address_injective (tr.sound (q.val+1) q.isLt).valid (sub hi) (sub hj)

theorem keep (mem : i ∈ inbox tr q a) :
    names tr q i = label tr q i ∧
      extended tr W q a i = oldPackets (W.pk z) List.ofFn tr q a.author i :=
  ⟨LocalName.address_stable (tr.certified q).valid (tr.log_inc q)
    ((tr.idx q).state.hist.sub a.author mem),Function.update_of_ne (before tr mem).ne ..⟩

theorem Received.extend (got : Received tr W q a key vs is) :
    Gate.Matches (scope tr q a) (names tr q) (extended tr W q a) vs is := by
  induction got with
  | nil => exact .nil
  | msg mem pub earlier rank group auth _ ih =>
    obtain ⟨same,old⟩ := keep (W := W) mem
    refine .msg (Finset.mem_insert_of_mem mem) ?_ ?_ ih
    · rw [same]
      exact identifier pub earlier rank group auth
    rw [old]
    exact (body mem pub rank).symm
  | note _ doc _ _ _ ih => exact .note (tag := (doc.signer,doc.seq)) rfl ih

theorem catalog_eq (covers : is.toFinset = inbox tr q a) :
    catalog M (extended tr W q a) is = catalog M (oldPackets (W.pk z) List.ofFn tr q a.author) is := by
  have same : (first is).map (extended tr W q a) =
      (first is).map (oldPackets (W.pk z) List.ofFn tr q a.author) := by
    apply List.map_congr_left
    intro i hi
    have sub := List.mem_toFinset.mpr hi
    rw [first_set,covers] at sub
    exact (keep sub).2
  rw [catalog,catalog,same]

theorem new_event (covers : is.toFinset = inbox tr q a) :
    (tr.idx q).state.hist.rank ∉ is := by
  intro mem
  have h := List.mem_toFinset.mpr mem
  rw [covers] at h
  exact (before tr h).false

end TraceGate

end BeeKEMVariants.Dynamic.D1Wire.Paged
