module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceUnion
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
theorem reconcile (le : n ≤ Q) (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1)) :
    let extra := extraAt tr n x vs
    let held := heldMain tr n x vs
    let e := held.card
    let d := parentsCount tr n held
    let u := (alive tr n held).card
    let field := k.along (W.pk z)
    let bytes := encoded tr n extra field (D1Wire.words (bits z))
    let dep := Archives.account out.state vs
    e ≤ n ∧ u ≤ e ∧ d ≤ e*(M-1) ∧
    (Archives.occupied out.state vs).card + extra.card ≤ n ∧
    Archives.packedBits out.state vs + bytes = materialBits d u k.width (bits z) ∧
    Archives.rawBits out.state vs + bytes =
      Archives.contexts vs + Delivery.weightBits x (Archives.retained vs) +
        materialBits d u k.width (bits z) ∧
    Archives.patchRows out.state vs + fragments tr n extra = d + 2*u ∧
    dep + fragments tr n extra ≤ 6*(Archives.occupied out.state vs).card +
      5*Archives.linkRows out.state vs + (d + 2*u) + Archives.explicitRows out.state vs := by
  intro extra held e d u field bytes dep
  obtain ⟨sub,disj,eq⟩ := merged tr n x vs
  obtain ⟨_,bound,inside⟩ := public_bound tr le sub
  have one := Archives.storage rpt (Delivery.unique_produced tr)
  have total := actual_size tr le sub honest (p := field) ok
  have count := public_rows tr le sub
  have key : Archives.packedBits out.state vs + bytes = materialBits d u k.width (bits z) := by
    rw [← show encoded tr n held field (D1Wire.words (bits z)) =
        materialBits d u k.width (bits z) from total,bytes_loaded tr rpt le]
    unfold held encoded
    rw [eq,Finset.sum_union disj]
    rfl
  have rows : Archives.patchRows out.state vs + fragments tr n extra = d + 2*u := by
    rw [← show fragments tr n held = d + 2*u from count,rows_loaded tr rpt le honest raw ok]
    unfold held fragments
    rw [eq,Finset.sum_union disj]
  refine ⟨(Finset.card_le_card sub).trans (seen_bound tr le),inside,bound,?_,key,?_,rows,?_⟩
  · unfold extra
    obtain ⟨card,src,_⟩ := inventory tr rpt le
    have all : (inbox tr n x).image (localID tr n) ⊆ available tr n := by
      intro u hu
      obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q,o,source,addr,_⟩ := origin_main tr le ((tr.base n).state.hist.sub x mem)
        W k group main aux
      have origin := (Meta.pool_iff tr le W k group main aux _).mpr ⟨_,source,rfl⟩
      rw [← addr]
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨_,(posts_iff tr le _).mpr origin,rfl⟩)
    rw [← card,← (combined_names tr le x vs).1]
    exact (Finset.card_le_card (Finset.union_subset all src)).trans (available_bound tr n)
  · rw [one.parts,add_assoc,key]
  exact (Nat.add_le_add_right one.total (fragments tr n extra)).trans (by omega)

end BeeKEMVariants.Dynamic.Space

end
