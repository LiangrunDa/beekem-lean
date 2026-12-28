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

theorem received (le : n ≤ Q) (p : Frontier.Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (f : Codec.Field k) (price : Delivery.Fee M)
    (m₀ : Directory.Memory) (folders : ℕ → Directory.Heap)
    (cells : Directory.Handle → Option (Directory.Record M Unit))
    (files : Directory.Handle → Option (Delivery.Original M))
    (legit : ∀ u ∈ us, Delivery.Authenticated (Meta.Produced tr W n k group main aux) x auth group u)
    (j window : ℕ) :
    let pool := Meta.Produced tr W n k group main aux
    let start := Delivery.Store.empty m₀ folders cells files
    let out := Delivery.run x f (bits z) auth price group start (us.take j)
    ∃ ws, Delivery.Report x f (bits z) auth price group pool start (us.take j) ws out ∧
      Archives.Storage x k (bits z) (us.take j) ws out.state ∧
      coreAt tr le window x + Archives.account out.state ws ≤
        need tr n window x + (6*(Archives.occupied out.state ws).card +
          5*Archives.linkRows out.state ws + Archives.patchRows out.state ws +
          Archives.explicitRows out.state ws) := by
  have net := Delivery.network tr p ordinary honest raw ok pos f price m₀ folders cells files legit
  obtain ⟨ws,report,saved⟩ := Archives.network (Delivery.unique_produced tr) net j
  exact ⟨ws,report,saved,Nat.add_le_add (direct_site tr le window x) saved.total⟩

end BeeKEMVariants.Dynamic.Space
end
