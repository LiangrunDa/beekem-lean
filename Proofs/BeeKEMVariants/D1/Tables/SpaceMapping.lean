module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceNames
public import Proofs.BeeKEMVariants.D1.Tables.SpaceDepot

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Wire

variable {Q M z n : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits}
    {W : Wire P} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}
    {group : Word} {main aux : Meta.Tags M}
    {x : Fin M} {auth : Meta.Auth M} {us : List Word}

open Delivery

variable {f : Codec.Field k} {price : Fee M} {d : Delivery.Store M}
    {out : Delivery.Result M} {vs : List (Delivery.Frame M)} {i : ℕ}

variable (rpt : Report x f (bits z) auth price group
    (Meta.Produced tr W n k group main aux) d us vs out)

theorem local_inj (le : n ≤ Q) :
    Set.InjOn (localID tr n) ↑(tr.base n).state.hist.seen := by
  intro i hi j hj eq
  exact Head.LocalName.address_injective (tr.sound n le).valid hi hj (Sum.inl.inj eq)

theorem from_main (le : n ≤ Q) {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    (lt : q.val < n) (pub : tr.Posted q a) (W : Wire P) (k : Code Word) (group tag : Word) :
    let v := Meta.message tr W q a k group tag
    let i := (tr.idx q).state.hist.rank
    i ∈ (tr.base n).state.hist.seen ∧ address v = localID tr n i ∧
    Recover.messages tr n i = tr.patch q := by
  intro v i
  have early : i ∈ (Meta.afterState tr q).hist.seen := by
    rw [Meta.history_eq tr pub]
    exact Finset.mem_insert_self ..
  have mem := (tr.later (show q.val+1 ≤ n from lt) le).hist.seen early
  obtain ⟨b,o⟩ := D1Access.origin le mem
  have eq := Option.some.inj (o.born.symm.trans (tr.birth pub))
  refine ⟨mem,?_,by rw [o.raw,eq]⟩
  change Sum.inl (Meta.causal tr q a).name = Sum.inl (Head.LocalName.address (tr.base n).state i)
  rw [← Meta.causal_stable tr pub lt le]
  rfl

include rpt in
theorem shared_patch (le : n ≤ Q) (h : i ∈ sharedAt tr n x vs)
    (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) :
    ∃ v ∈ Archives.retained vs, ∃ a,
      Located x k (bits z) vs (Archives.after vs) out.state v (Archives.slot vs v) a ∧
      address v = localID tr n i ∧
      v.data = D1Wire.write (k.along (W.pk z)) (D1Wire.words (bits z)) (Recover.messages tr n i) ∧
      Meta.keyPackets k (bits z) v =
        (D1Wire.represent (W.pk z) List.ofFn (Recover.messages tr n i),[]) := by
  obtain ⟨site,mainID⟩ := Finset.mem_filter.mp h
  obtain ⟨v,hv,addr⟩ := List.mem_map.mp (List.mem_toFinset.mp mainID)
  obtain ⟨q,o,made,key,payload⟩ := origin_main tr le ((tr.base n).state.hist.sub x site)
    W k group main aux
  have same := Delivery.unique_produced tr (rpt.batch.source v hv) made (addr.trans key.symm)
  have saved := Archives.storage rpt (Delivery.unique_produced tr)
  have mem := (saved.exactly v).mpr hv
  obtain ⟨a,located⟩ := saved.complete v mem
  refine ⟨v,mem,a,located,addr,same ▸ payload,?_⟩
  rw [same,Meta.packet_fields tr honest o.pub raw ok,o.raw]

end BeeKEMVariants.Dynamic.Space

end
