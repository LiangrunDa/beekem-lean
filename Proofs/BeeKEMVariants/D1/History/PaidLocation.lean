module

public import Proofs.BeeKEMVariants.D1.History.PaidCache
public import Proofs.BeeKEMVariants.D1.History.Correct

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {Q M i j n k : ℕ} {x : Fin M} {A α β γ Sig : Type}
    {g t : Variants.C1.History (Fin M)} {st ft : Ledger.State (Fin M)}

def loc (g : Variants.C1.History (Fin M)) (i : ℕ) (x : Fin M) :=
  (latest g.event (g.dag.atEvent i) x).bind (Recover.position g i)

theorem loc_stable (ext : g.Extends t) (mem : i ∈ g.seen) (x : Fin M) :
    loc t i x = loc g i x := by
  simp only [loc,latest,ext.rows_event mem,Recover.position,Recover.layout_stable ext mem]

theorem latest_row (hit : latest g.event (g.dag.atEvent i) x = some j) :
    (g.event j).row = some x := by
  unfold latest at hit
  split at hit
  · rename_i non
    obtain rfl := Option.some.inj hit
    exact (Finset.mem_filter.mp (Finset.max'_mem _ non)).2
  contradiction

theorem loc_iff {v : Stage.Version Q M} (fit : v.ok (Roster.roster g (g.dag.atEvent i)))
    (index : D1Recovery.Index (Birth.tag Q M) v.n v.nodes (Recover.position g i)) :
    (loc g i x).isSome = true ↔ Active g.dag g.event (g.dag.atEvent i) x := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨j,hj,pos⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hv,he⟩ := (index _ _).mp pos
    obtain ⟨y,hy⟩ := Roster.mem_roster.mp (fit.mem_of_leaf hv he)
    have eq := Option.some.inj ((Roster.address_row hy).2.1.symm.trans (latest_row hj))
    exact eq ▸ (Roster.address_iff.mp hy).1
  intro old
  have key := Roster.address_source old
  obtain ⟨a,ha,he⟩ := fit.locate (Roster.mem_roster.mpr ⟨_,key⟩)
  exact ⟨a,Option.bind_eq_some_iff.mpr
    ⟨_,(Roster.address_iff.mp key).2,(index _ _).mpr ⟨ha,he⟩⟩⟩

def Located (g : Variants.C1.History (Fin M)) : Prop :=
  ∀ i ∈ g.seen, ∀ x, (loc g i x).isSome = true ↔ Active g.dag g.event (g.dag.atEvent i) x

theorem located_trace (tr : Stage.Trace Q M α β γ A) (le : n ≤ Q) :
    Located (tr.base n).state.hist :=
  fun i hi _ ↦ loc_iff ((tr.sound n le).cat i hi) (Recover.index_trace tr le hi)

open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
    {m l r : ℕ → ℕ} {p : Frontier.Inputs S W m l r} {z : ℕ}
    {w : Stage.Public Q M (P z).PK (IdealSecret.Bits (bits z))}
    {d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (IdealSecret.Bits (bits z))}

theorem located_correct (good : D1Correct.Correct p z k d w) : Located w.idx.state.hist := by
  intro i hi x
  let g := w.idx.state.hist
  have wf := good.state (g.dag.atEvent i) (g.dag.event_subset g.closed hi)
    (g.dag.event_closed i)
  have ne : (g.dag.atEvent i).Nonempty := ⟨_,Finset.mem_insert_self ..⟩
  have unique : ¬g.dag.Fork (g.dag.atEvent i) :=
    fun h ↦ h.2 i (Finset.mem_insert_self ..) rfl
  obtain ⟨j,one,_⟩ := wf.single ne unique
  have eq : j = i := Option.some.inj (one.id.symm.trans (D1Correct.head_iff.mpr rfl))
  subst j
  have shape := one.shape
  change (D1Correct.historical g i).tree = _ at shape
  rw [D1Correct.event_state] at shape
  have layout : Recover.layout g i = Recover.scrub (w.idx.book i) := Option.some.inj shape
  apply loc_iff one.valid
  change D1Recovery.Index _ _ _ (Recover.position g i)
  unfold Recover.position
  rw [layout,Recover.scrub_scan]
  exact D1Recovery.scan_correct one.valid

def packetLoc (e : Stage.Entry M α γ) (past : ∀ j ∈ e.past, Stage.Entry M α γ)
    (x : Fin M) (ok : Recover.Coherent (D1Correct.packetView e past ([] : Stage.Held Unit)) x) :=
  let s := insert e.id e.past
  let event := fun j ↦ if h : j ∈ e.past then (past j h).event else e.event
  let state := D1Correct.materialize (Recover.localHistory ok) s
  state.tree.bind fun v ↦ (latest event s x).bind (D1Recovery.scan (Birth.tag 1 M) v.n v.nodes)

theorem packetLoc_eq (w : Stage.Public Q M α γ) (mem : i ∈ w.idx.state.hist.seen) (x : Fin M) :
    packetLoc (w.fetch i) (fun j _ ↦ w.fetch j) x
      (D1Correct.packet_coherent mem x ([] : Stage.Held Unit)) = loc w.idx.state.hist i x := by
  let g := w.idx.state.hist
  let evt (j : ℕ) := if j ∈ g.dag.past i then g.event j else g.event i
  let input := D1Correct.localPacket w i ([] : Stage.Held Unit)
  let valid := D1Correct.packet_coherent mem x ([] : Stage.Held Unit)
  have rowEq : rows evt (g.dag.atEvent i) x = rows g.event (g.dag.atEvent i) x := by
    apply Finset.filter_congr
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · simp [evt]
    simp [evt,old]
  change (D1Correct.materialize (Recover.localHistory valid) input.seen).tree.bind
      (fun v ↦ (latest evt (g.dag.atEvent i) x).bind
        (D1Recovery.scan (Birth.tag 1 M) v.n v.nodes)) = _
  rw [show D1Correct.materialize (Recover.localHistory valid) input.seen =
    D1Correct.historical g i from D1Correct.packet_state mem x _ _, D1Correct.event_state]
  simp only [Option.bind_some,loc,Recover.position,latest,rowEq]
  rfl

end BeeKEMVariants.Dynamic.D1Paid
end
