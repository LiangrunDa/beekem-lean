module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialFrames
public import Proofs.BeeKEMVariants.D1.Transport.RelayNamed

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

theorem included (le : b.val ≤ n) (bound : n ≤ Q) (e : Event (Fin M)) :
    response tr n b e ⊆ HotWire.archive tr n e.author :=
  List.map_subset _ ((Depot.subset _ _).trans (Meta.retain tr le bound e.author))

theorem cache_slice (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q)
    {ps : List (Note (Fin M) Unit)} (sub : ps ⊆ HotWire.archive tr n e.author)
    (haveAll : response tr n b e ⊆ ps) :
    Depot.get (Depot.keep ps) (HotWire.refs tr b e) =
      (some (response tr n b e),(response tr n b e).length) := by
  have seq : ((HotWire.archive tr n e.author).map Note.seq).Nodup := by
    rw [HotWire.archive,List.map_map]
    change ((Meta.papers tr n e.author).map Head.Note.seq).Nodup
    rw [((D1Paid.material tr bound).notes e.author).sequence]
    simp [List.nodup_range]
  apply Depot.cached _ sub seq haveAll
  rw [HotWire.archive,Depot.keep_eq]
  exact obtained tr pub prior bound
theorem verified_slice (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) :
    let docs := response tr n b e
    Depot.get (Depot.keep docs) (HotWire.refs tr b e) = (some docs,docs.length) ∧
      docs.length + (names docs).length ≤ Directory.Archive.charged (docs.map Packet.aux) := by
  exact ⟨cache_slice tr pub prior bound (included tr prior.le bound e) (List.Subset.refl _),
    relations _⟩
end Proofs.BeeKEM.Variants.C1.Material
