module

public import Proofs.BeeKEMVariants.D1.Tables.SpacePrefix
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

def originals (vs : List (Delivery.Frame M)) := (vs.map Delivery.address).toFinset

def localID (n i : ℕ) : Directory.Id M := .inl (Head.LocalName.address (tr.base n).state i)

def sharedAt (n : ℕ) (x : Fin M) (vs : List (Delivery.Frame M)) :=
  (inbox tr n x).filter fun i ↦ localID tr n i ∈ originals vs

def extraAt (n : ℕ) (x : Fin M) (vs : List (Delivery.Frame M)) :=
  inbox tr n x \ sharedAt tr n x vs

variable (rpt : Report x f (bits z) auth price group
    (Meta.Produced tr W n k group main aux) d us vs out)

include rpt in
theorem inventory (le : n ≤ Q) :
    (originals vs).card = (Archives.occupied out.state vs).card ∧
    originals vs ⊆ available tr n ∧ (originals vs).card ≤ n := by
  have one := Archives.storage rpt (Delivery.unique_produced tr)
  have eq : originals vs = originals (Archives.retained vs) := by
    ext j
    simp only [originals,List.mem_toFinset,List.mem_map,one.exactly]
  have count : (originals vs).card = (Archives.occupied out.state vs).card := by
    rw [eq,one.loaded,originals,List.toFinset_card_of_nodup one.once,List.length_map]
  have sub : originals vs ⊆ available tr n := by
    intro j hj
    obtain ⟨v,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    have paid := (Meta.pool_iff tr le W k group main aux _).mpr
      ⟨v,rpt.batch.source _ hit,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨Meta.cachePacket v,(posts_iff tr le _).mpr paid,rfl⟩)
  exact ⟨count,sub,(Finset.card_le_card sub).trans (available_bound tr n)⟩

theorem origin_main (le : n ≤ Q) (h : i ∈ (tr.base n).state.hist.seen)
    (W : Wire P) (k : Code Word) (group : Word) (main aux : Meta.Tags M) :
    ∃ q : Fin Q, D1Access.Origin tr n i q ∧
      let a := (tr.base n).state.hist.event i
      let v := Meta.message tr W q a k group (Meta.tagAt tr main q a)
      Meta.Produced tr W n k group main aux v ∧ address v = localID tr n i ∧
      v.data = D1Wire.write (k.along (W.pk z)) (D1Wire.words (bits z)) (Recover.messages tr n i) := by
  obtain ⟨q,o⟩ := D1Access.origin le h
  refine ⟨q,o,⟨.inl ⟨q,o.earlier,_,o.pub,rfl⟩,?_,?_⟩⟩
  · change Sum.inl (Meta.causal tr q ((tr.base n).state.hist.event i)).name =
      Sum.inl (Head.LocalName.address (tr.base n).state i)
    rw [← Meta.causal_stable tr o.pub o.earlier le]
    change Sum.inl (Head.LocalName.address (tr.base n).state (tr.idx q).state.hist.rank) = _
    rw [o.rank]
  rw [o.raw]
  rfl

theorem combined_names (le : n ≤ Q) (x : Fin M) (vs : List (Delivery.Frame M)) :
    let old := (inbox tr n x).image (localID tr n)
    (old ∪ originals vs).card = (originals vs).card + (extraAt tr n x vs).card ∧
    (old ∩ originals vs).card = (sharedAt tr n x vs).card := by
  intro old
  have inj : Set.InjOn (localID tr n) ↑(inbox tr n x) := by
    intro i hi j hj eq
    exact Head.LocalName.address_injective (tr.sound n le).valid
      ((tr.base n).state.hist.sub _ hi) ((tr.base n).state.hist.sub _ hj) (Sum.inl.inj eq)
  have eq : old ∩ originals vs = (sharedAt tr n x vs).image (localID tr n) := by
    ext u
    simp only [old,sharedAt,Finset.mem_inter,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨j,h,rfl⟩,ok⟩
      exact ⟨j,⟨h,ok⟩,rfl⟩
    rintro ⟨j,⟨h,ok⟩,rfl⟩
    exact ⟨⟨j,h,rfl⟩,ok⟩
  have sub : sharedAt tr n x vs ⊆ inbox tr n x := Finset.filter_subset _ _
  have eq' : (old ∩ originals vs).card = (sharedAt tr n x vs).card := by
    rw [eq]
    exact Finset.card_image_of_injOn (inj.mono sub)
  have a : old.card = (inbox tr n x).card := Finset.card_image_of_injOn inj
  have bound := Finset.card_le_card sub
  have b := Finset.card_union_add_card_inter old (originals vs)
  refine ⟨?_,eq'⟩
  rw [extraAt,Finset.card_sdiff_of_subset sub]
  omega

end BeeKEMVariants.Dynamic.Space

end
