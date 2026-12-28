module

public import Proofs.BeeKEMVariants.D1.Stream.Dues
public import Proofs.BeeKEMVariants.D1.Stream.Joint

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire

variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {key : Code Word}
    (ok : Account p x c d k w clock u X I key) (sim : Simulates S W z c d)

open D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry

variable {n : ℕ} (group : Word) (tags aux : Tags M)

include ok in
theorem Account.exact_primary (q : Fin Q) :
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    (primary p d x k w clock u key group tags q).elim 0 (fun out ↦ out.value.length) =
      ((tr.idx q).event (tr.cmd q)).elim 0
        (fun a ↦ fullPrice tr q a key group (tagAt tr tags q a)) := by
  dsimp only
  cases pub : ((Play.actual z x c X k (Play.threshold Q M false) I).idx q).event
      ((Play.actual z x c X k (Play.threshold Q M false) I).cmd q) with
  | none =>
    rw [(ok.silent q pub).2 group tags]
    rfl
  | some a =>
    obtain ⟨out,eq,claimed,_⟩ := ok.published pub group tags
    rw [eq]
    exact claimed.length

include ok sim in
theorem Account.exact (le : n ≤ Q) :
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    total p d x k w clock u key n group tags aux =
      accumulate tr n (due tr n key group tags aux) := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  dsimp only
  unfold total
  rw [ok.toWitness.tracks sim _ le]
  simp_rw [ok.exact_primary group tags]
  change accumulate tr n (fun q a ↦ fullPrice tr q a key group (tagAt tr tags q a)) +
    billed (tr.base n).state tr.anchor group aux (allPapers tr n) = _
  rw [sum_incident tr le]
  exact (sum_both tr _ _ le).symm

end BeeKEMVariants.Dynamic.Stream
end
