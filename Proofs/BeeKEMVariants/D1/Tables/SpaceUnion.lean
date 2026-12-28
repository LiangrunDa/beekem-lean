module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceRemap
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

include rpt in
theorem bytes_loaded (le : n ≤ Q) :
    Archives.packedBits out.state vs =
      encoded tr n (loadedMain tr n vs) (k.along (W.pk z)) (D1Wire.words (bits z)) := by
  have one := Archives.storage rpt (Delivery.unique_produced tr)
  have rows := (Archives.rows rpt (Delivery.unique_produced tr)).2.2.1
  have keep := preserved_keys tr rpt
  rw [rows,Archives.retainCost,encoded,loadedMain,← keep]
  apply remap tr le _ _ _ one.once
  intro v mem
  rcases rpt.batch.source v ((one.exactly v).mp mem) with
    ⟨q,lt,a,pub,rfl⟩ | ⟨q,_,y,j,rs,_,_,rfl⟩
  · obtain ⟨hi,addr,same⟩ := from_main tr le lt pub W k group (Meta.tagAt tr main q a)
    exact .inl ⟨_,hi,addr,by rw [same]; rfl⟩
  exact .inr ⟨fun _ h ↦ (by cases h),rfl⟩

include rpt in
theorem rows_loaded (le : n ≤ Q) (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) :
    Archives.patchRows out.state vs = fragments tr n (loadedMain tr n vs) := by
  have one := Archives.storage rpt (Delivery.unique_produced tr)
  have keep := preserved_keys tr rpt
  rw [one.patches,Archives.retainCost,fragments,loadedMain,← keep]
  apply remap tr le _ _ _ one.once
  intro v mem
  rcases rpt.batch.source v ((one.exactly v).mp mem) with
    ⟨q,lt,a,pub,rfl⟩ | ⟨q,_,y,j,rs,_,_,rfl⟩
  · obtain ⟨hi,addr,same⟩ := from_main tr le lt pub W k group (Meta.tagAt tr main q a)
    refine .inl ⟨_,hi,addr,?_⟩
    rw [Meta.packet_fields tr honest pub raw ok,same]
    exact List.length_map _
  exact .inr ⟨fun _ h ↦ (by cases h),rfl⟩

def heldMain (n : ℕ) (x : Fin M) (vs : List (Delivery.Frame M)) :=
  loadedMain tr n vs ∪ inbox tr n x

theorem merged (n : ℕ) (x : Fin M) (vs : List (Delivery.Frame M)) :
    heldMain tr n x vs ⊆ (tr.base n).state.hist.seen ∧
    Disjoint (loadedMain tr n vs) (extraAt tr n x vs) ∧
    heldMain tr n x vs = loadedMain tr n vs ∪ extraAt tr n x vs := by
  refine ⟨Finset.union_subset (Finset.filter_subset _ _) ((tr.base n).state.hist.sub x),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i new old
    obtain ⟨seen,off⟩ := Finset.mem_sdiff.mp old
    exact off (Finset.mem_filter.mpr ⟨seen,(Finset.mem_filter.mp new).2⟩)
  ext i
  simp only [heldMain,Finset.mem_union,extraAt,Finset.mem_sdiff,sharedAt,
    loadedMain,Finset.mem_filter]
  have valid : i ∈ inbox tr n x → i ∈ (tr.base n).state.hist.seen :=
    fun h ↦ (tr.base n).state.hist.sub x h
  tauto

end BeeKEMVariants.Dynamic.Space

end
