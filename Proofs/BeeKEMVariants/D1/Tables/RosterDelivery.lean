module

public import Proofs.BeeKEMVariants.D1.Tables.RosterMerge

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

variable {t : View} {e : Variants.C1.Event (Fin M)}
  {state : Ledger.State (Fin M)} {r : Request (Fin M)}

def additional (g : Variants.C1.History (Fin M)) (x : Fin M) (i : Nat) :=
  missing (g.inbox x) (g.inbox x ∪ g.dag.atEvent i)

theorem receive_chain (x : Fin M) (known : i ∈ g.seen) :
    Chain g (g.inbox x) (additional g x i) ((g.receive x i).inbox x) := by
  have sub : (g.receive x i).inbox x ⊆ g.seen := (g.receive x i).sub x
  have cl : g.dag.Closed ((g.receive x i).inbox x) := (g.receive x i).localClosed x
  have incl : g.inbox x ⊆ (g.receive x i).inbox x := by
    rw [History.receive_inbox g x i known]
    exact Finset.subset_union_left
  have chain := chain_missing sub cl (g.localClosed x) incl
  rw [History.receive_inbox g x i known] at chain ⊢
  exact chain

theorem additional_one (hi : i ∉ g.inbox x) (ready : g.dag.past i ⊆ g.inbox x) :
    additional g x i = [i] := by
  have diff : (g.inbox x ∪ g.dag.atEvent i) \ g.inbox x = {i} := by
    ext j
    rw [Finset.mem_sdiff,Finset.mem_union,DAG.atEvent,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h ↦ (h.1.resolve_left h.2).resolve_right (fun hx ↦ h.2 (ready hx)),
      fun h ↦ ⟨.inr (.inl h),h.symm ▸ hi⟩⟩
  rw [additional,missing,diff,Finset.sort_singleton]

theorem delivery_complete
    (rep : Range.Index.Represents state.hist.dag state.hist.event (state.hist.inbox x) idx)
    (hit : Ledger.plan state r = .receive x i) :
    let g := state.hist
    let s := g.inbox x
    let h := (Ledger.step state r).hist
    let t := h.inbox x
    let is := additional g x i
    let as := packets g is
    let b := prepare idx (drops g s) as
    let xs := rows g s
    let ys := b.merge idx (binding g s) xs
    let n := (Roster.roster h t).card
    ys = rows h t ∧ read (as.foldl rekey (last g s)) ys = Stage.listAt h t ∧
      as.foldl rekey (last g s) = last h t ∧ as.foldl recount (drops g s) = drops h t ∧
      Range.Index.Represents h.dag h.event t (as.foldl advance idx) ∧
      (b.first idx xs).1.length ≤ n + is.length ∧
      (b.first idx xs).2 ≤ n + is.length + 1 ∧
      (b.extra (binding g s)).length ≤ is.length := by
  obtain ⟨_,_,known,_,eq,_⟩ := Ledger.receive_origin hit
  rw [eq]
  have chain := receive_chain x known
  obtain ⟨addr,count,index⟩ := chain.metadata rep
  exact ⟨chain.merge_eq rep,chain.listAt_eq rep,addr,count,index,chain.reads rep⟩

theorem reset_value {Q : Nat} (q : Fin Q)
    (rep : Range.Index.Represents g.dag g.event (g.inbox e.author) idx) :
    let s := g.inbox e.author
    let a := localItem g e
    let ys := (plan idx (binding g s) (drops g s) a).apply (rows g s)
    let xs := read (rekey (last g s) a) ys
    (⟨xs.length, Roster.rebuild (Birth.tag Q M) (Birth.names M q) xs, Heap.parents xs.length⟩ :
      Stage.Version Q M) = Stage.reset q g e := by
  dsimp only
  rw [issue_edit rep,(issue rep).addr,read_rows]
  rfl

theorem rebuild_publish {Q : Nat} (q : Fin Q) (db : Stage.Book Q M)
    (rep : Range.Index.Represents g.dag g.event (g.inbox e.author) idx)
    (restart : Stage.sourceVersion db g e.author = none) :
    let s := g.inbox e.author
    let a := localItem g e
    let ys := (plan idx (binding g s) (drops g s) a).apply (rows g s)
    let xs := read (rekey (last g s) a) ys
    (⟨xs.length, Roster.rebuild (Birth.tag Q M) (Birth.names M q) xs, Heap.parents xs.length⟩ :
      Stage.Version Q M) = Stage.publish db q g e := by
  rw [Stage.publish,restart]
  exact reset_value q rep

end BeeKEMVariants.Dynamic.HotRoster
