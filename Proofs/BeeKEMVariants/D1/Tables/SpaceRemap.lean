module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceMapping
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

def loadedMain (n : ℕ) (ws : List (Delivery.Frame M)) :=
  (tr.base n).state.hist.seen.filter fun i ↦ localID tr n i ∈ originals ws

theorem loaded_head (v : Delivery.Frame M) (ws : List (Delivery.Frame M)) (i : ℕ) :
    i ∈ loadedMain tr n (v::ws) ↔ i ∈ (tr.base n).state.hist.seen ∧
      (localID tr n i = address v ∨ i ∈ loadedMain tr n ws) := by
  simp only [loadedMain,Finset.mem_filter,originals,List.map_cons,List.mem_toFinset,
    List.mem_cons]
  tauto

theorem remap (le : n ≤ Q) (cost : Delivery.Frame M → ℕ) (per : ℕ → ℕ)
    (ws : List (Delivery.Frame M)) (once : (ws.map address).Nodup)
    (priceOf : ∀ v ∈ ws,
      (∃ i ∈ (tr.base n).state.hist.seen, address v = localID tr n i ∧ cost v = per i) ∨
      ((∀ i, localID tr n i ≠ address v) ∧ cost v = 0)) :
    (ws.map cost).sum = ∑ i ∈ loadedMain tr n ws, per i := by
  induction ws with
  | nil => simp [loadedMain,originals]
  | cons v ws ih =>
    rw [List.map_cons,List.nodup_cons] at once
    have tail := ih once.2 (fun w h ↦ priceOf w (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.sum_cons,tail]
    rcases priceOf v List.mem_cons_self with ⟨i,mem,key,eq⟩ | ⟨off,eq⟩
    · have none : i ∉ loadedMain tr n ws := by
        intro h
        have h' := (Finset.mem_filter.mp h).2
        rw [← key] at h'
        exact once.1 (List.mem_toFinset.mp h')
      have change : loadedMain tr n (v::ws) = insert i (loadedMain tr n ws) := by
        ext j
        rw [loaded_head,Finset.mem_insert,key]
        constructor
        · rintro ⟨hj,eq'|old⟩
          · exact .inl (local_inj tr le hj mem eq')
          exact .inr old
        rintro (rfl | old)
        · exact ⟨mem,.inl rfl⟩
        exact ⟨(Finset.mem_filter.mp old).1,.inr old⟩
      rw [change,Finset.sum_insert none,eq]
    have keep : loadedMain tr n (v::ws) = loadedMain tr n ws := by
      ext j
      rw [loaded_head,or_iff_right (off j)]
      exact and_iff_right_of_imp fun h ↦ (Finset.mem_filter.mp h).1
    rw [keep,eq,zero_add]

include rpt in
theorem preserved_keys :
    originals (Archives.retained vs) = originals vs := by
  have one := Archives.storage rpt (Delivery.unique_produced tr)
  ext j
  simp only [originals,List.mem_toFinset,List.mem_map,one.exactly]

end BeeKEMVariants.Dynamic.Space

end
