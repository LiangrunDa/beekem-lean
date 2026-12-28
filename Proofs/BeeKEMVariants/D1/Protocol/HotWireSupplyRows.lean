module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWirePacket

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

open D1Wire

def Positions (n : ℕ) (xs : List (Meta.Item M)) : Prop :=
  let data := (tr.step n).value.app.data
  ∀ key ∈ visible xs,
    ∃ i, ∃ hi : i ∈ data.idx.state.hist.seen,
      address data.idx.state i = key ∧
      (∀ j ∈ data.idx.state.hist.dag.past i, address data.idx.state j ∈ visible xs) ∧
      (∃ c u a, Home.Origin tr n i c u a ∧ (Stamp.fields tr c a).name = key ∧
        (Stamp.fields tr c a).packet.event = data.idx.state.hist.event i) ∧
      ∀ x, D1Paid.localRecords data.idx.state x xs key =
        some (D1Paid.packetLoc (data.fetch i) (fun j _ ↦ data.fetch j) x
          (D1Correct.packet_coherent hi x ([] : Stage.Held Unit)))

variable {xs : List (Meta.Item M)} {db : Cache (Fin M)}

theorem positions (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q)
    (sup : Supply tr n b e xs db) : Positions tr n xs := by
  intro key hit
  have sorted := sup.names
  have mem := hit
  rw [sorted] at mem
  obtain ⟨i,old,rfl⟩ := List.mem_map.mp mem
  rw [Finset.mem_sort] at old
  have mat := D1Paid.material tr bound
  have root := (mat.origins _ (D1Paid.issued_archive tr pub prior bound)).known
  have known := (tr.base n).state.hist.closed _ root old
  refine ⟨i,known,rfl,?_,?_,?_⟩
  · intro j before
    rw [sorted]
    refine List.mem_map.mpr ⟨j,?_,rfl⟩
    rw [Finset.mem_sort]
    exact (tr.base n).state.hist.dag.trans old before
  · obtain ⟨c,u,a,src⟩ := Home.origin tr n bound known
    have eq := ((address_iff mat.valid).mp src.index).2
    refine ⟨c,u,a,src,eq.symm,?_⟩
    rw [Stamp.packet,src.packet]
    rfl
  intro x
  rw [D1Paid.localRecords,ite_eq_left hit]
  exact D1Paid.record_packet (tr.step n).value.app.data mat.valid known x

theorem papers (n : ℕ) (y : Fin M) :
    ∀ v ∈ (archive tr n y).map Packet.aux, Meta.pool tr n v := by
  intro v hv
  obtain ⟨a,hit,rfl⟩ := List.mem_map.mp hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
  exact .aux hp
end Proofs.BeeKEM.Variants.C1.HotWire
