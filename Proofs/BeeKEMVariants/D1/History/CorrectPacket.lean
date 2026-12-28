module

public import Proofs.BeeKEMVariants.D1.History.CorrectEvent

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Correct

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Stage Birth Roster Recover

variable {Q M i j n z k : ℕ} {A α β γ : Type} {x u : Fin M} {q : Fin Q}
  {g h : Variants.C1.History (Fin M)} {s : View} {c : Stage.Index Q M}
  {a : Variants.C1.Event (Fin M)}

def packetView (e : Stage.Entry M α γ) (past : ∀ j ∈ e.past, Stage.Entry M α γ)
    (held : Held β) : Stage.Snapshot M α β γ :=
  let v := insert e.id e.past
  ⟨v,0,(v.sort (· ≤ ·)).map (fun j ↦ if h : j ∈ e.past then past j h else e),held⟩

def localPacket (d : Stage.Public Q M α γ) (i : ℕ) (held : Held β) :=
  packetView (d.fetch i) (fun j _ ↦ d.fetch j) held

section Slice

variable {d : Stage.Public Q M α γ}

private def restrict (g : Variants.C1.History (Fin M)) (mem : i ∈ g.seen) :
    Variants.C1.History (Fin M) where
  seen := g.dag.atEvent i
  dag := g.dag
  event := g.event
  inbox _ := g.dag.atEvent i
  closed := g.dag.event_closed _
  sub _ := Finset.Subset.refl _
  localClosed _ := g.dag.event_closed _
  positive j hj := g.positive j (g.dag.event_subset g.closed mem hj)
  mine _ hj := hj
  ordered a ha b hb := g.ordered a (g.dag.event_subset g.closed mem ha) b
    (g.dag.event_subset g.closed mem hb)

private def temporary (d : Stage.Public Q M α γ) (mem : i ∈ d.idx.state.hist.seen) :
    Stage.Public Q M α γ :=
  ⟨⟨fun _ ↦ blank Q M,⟨none,restrict d.idx.state.hist mem,∅,[]⟩,fun _ ↦ false⟩,d.messages⟩

private theorem packet_eq (mem : i ∈ d.idx.state.hist.seen) (x : Fin M) (held : Held β) :
    localPacket d i held = (temporary d mem).snapshot x held := by
  let g := d.idx.state.hist
  change Stage.Snapshot.mk (g.dag.atEvent i) 0
    (((g.dag.atEvent i).sort (· ≤ ·)).map (fun j ↦ if j ∈ g.dag.past i then d.fetch j else
      d.fetch i)) held = ⟨_,0,((g.dag.atEvent i).sort (· ≤ ·)).map d.fetch,held⟩
  congr 1
  apply List.map_congr_left
  intro j hj
  rcases Finset.mem_insert.mp ((Finset.mem_sort _).mp hj) with rfl | hj
  · simp
  rw [ite_eq_left hj]

theorem packet_coherent (mem : i ∈ d.idx.state.hist.seen) (x : Fin M) (held : Held β) :
    Coherent (localPacket d i held) x := by
  rw [packet_eq mem x]
  exact snapshot_coherent _ _ _

private def complete (g : Variants.C1.History (Fin M)) :
    Variants.C1.History (Fin M) where
  seen := g.seen
  dag := g.dag
  event := g.event
  inbox _ := g.seen
  closed := g.closed
  sub _ := Finset.Subset.refl _
  localClosed _ := g.closed
  positive := g.positive
  mine _ hj := hj
  ordered := g.ordered

private theorem widen (g : Variants.C1.History (Fin M)) : g.Extends (complete g) :=
  ⟨Finset.Subset.refl _,g.sub,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

private theorem include_slice (g : Variants.C1.History (Fin M)) (mem : i ∈ g.seen) :
    (restrict g mem).Extends (complete g) :=
  ⟨g.dag.event_subset g.closed mem,fun _ ↦ g.dag.event_subset g.closed mem,fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩

theorem packet_state (mem : i ∈ d.idx.state.hist.seen) (x : Fin M) (held : Held β) :
    ∀ ok : Coherent (localPacket d i held) x,
      materialize (localHistory ok) (localPacket d i held).seen = historical d.idx.state.hist i := by
  rw [packet_eq mem x]
  intro ok
  let g := d.idx.state.hist
  have eq := local_state (temporary d mem) x held (Finset.Subset.refl _)
  exact eq.trans (((stable (include_slice g mem) (Finset.Subset.refl _)).symm).trans
    (stable (widen g) (g.dag.event_subset g.closed mem)))

end Slice

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r)

variable {w : Stage.Public Q M (P z).PK (Bits (bits z))}

theorem packet_resume (mem : i ∈ w.idx.state.hist.seen) (x : Fin M) (held : Held (P z).SK) :
    ∀ ok : Coherent (localPacket w i held) x,
      resume p.program W z (message S z) (localPacket w i held) x ok i =
        let g := w.idx.state.hist
        D1Recovery.read p.program z g.dag g.event (g.dag.atEvent i) i x (position g i)
          (slice W z M (latestPacket w.messages (g.dag.atEvent i))) (encodeHeld (message S z) held) := by
  rw [packet_eq mem x]
  intro ok
  let g := w.idx.state.hist
  have inside : i ∈ (restrict g mem).seen := Finset.mem_insert_self ..
  have eq : position (temporary w mem).idx.state.hist i = position g i := by
    change position (restrict g mem) _ = _
    unfold position
    rw [← layout_stable (include_slice g mem) inside,layout_stable (widen g) mem]
  rw [resume_eq]
  dsimp only
  rw [eq]
  rfl

def processMessage (z : ℕ) (x : Fin M) (e : Stage.Entry M (P z).PK (Bits (bits z)))
    (past : ∀ j ∈ e.past, Stage.Entry M (P z).PK (Bits (bits z))) (j : ℕ) (sk : (P z).SK)
    (ok : Coherent (packetView e past [(j,some sk)]) x) : State M × Option Word :=
  let snap := packetView e past [(j,some sk)]
  (materialize (localHistory ok) snap.seen,
    (resume p.program W z (message S z) snap x ok e.id).map Prod.fst)

theorem process_packet (mem : i ∈ w.idx.state.hist.seen) (x : Fin M) (j : ℕ) (sk : (P z).SK) :
    processMessage p z x (w.fetch i) (fun b _ ↦ w.fetch b) j sk
      (packet_coherent mem x [(j,some sk)]) =
      let g := w.idx.state.hist
      (historical g i,
        (D1Recovery.read p.program z g.dag g.event (g.dag.atEvent i) i x (position g i)
          (slice W z M (latestPacket w.messages (g.dag.atEvent i))) [(j,message S z sk)]).map
            Prod.fst) :=
  congrArg₂ Prod.mk (packet_state mem x _ _)
    (congrArg (Option.map Prod.fst) (packet_resume p mem x _ _))

end BeeKEMVariants.Dynamic.D1Correct
end
