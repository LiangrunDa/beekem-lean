module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedBatch
public import Proofs.BeeKEMVariants.D1.Tables.HistoryOnline

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {z : Site M} {a : Item M} {is : List Nat}

def gap (g : Variants.C1.History (Fin M)) (x : Fin M) (i : Nat) :=
  (g.inbox x ∪ g.dag.atEvent i) \ g.inbox x

def Supply (g : Variants.C1.History (Fin M)) (x : Fin M) (i : Nat)
    (f : Nat → Nat) (as : List (Item M)) :=
  ∃ is, Boundary.Topo g.dag (gap g x i) is ∧
    as = (packets g is).map (CatchUp.moveItem f)

variable {as : List (Item M)}

theorem Supply.exists (g : Variants.C1.History (Fin M)) (x : Fin M) (i : Nat) (f : Nat → Nat) :
    Supply g x i f ((packets g (additional g x i)).map (CatchUp.moveItem f)) :=
  ⟨_,Boundary.Topo.sorted g.dag (gap g x i),rfl⟩

theorem Supply.length (src : Supply g x i f as) : as.length = (gap g x i).card := by
  obtain ⟨is,top,rfl⟩ := src
  rw [List.length_map,packets,List.length_map,← top.listed,List.toFinset_card_of_nodup top.nodup]

theorem Supply.single (src : Supply g x i f as)
    (fresh : i ∉ g.inbox x) (ready : g.dag.past i ⊆ g.inbox x) :
    as = [CatchUp.moveItem f (incoming g i)] := by
  have eq : gap g x i = {i} := by
    ext j
    rw [gap,Finset.mem_sdiff,Finset.mem_union,DAG.atEvent,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h ↦ (h.1.resolve_left h.2).resolve_right (fun m ↦ h.2 (ready m)),
      fun h ↦ ⟨.inr (.inl h),h.symm ▸ fresh⟩⟩
  obtain ⟨is,top,rfl⟩ := src
  have size : is.length = 1 := by
    rw [← List.toFinset_card_of_nodup top.nodup,top.listed,eq,Finset.card_singleton]
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp size
  have hit : j ∈ ({i} : View) := by
    rw [← eq,← top.listed]
    exact List.mem_toFinset.mpr List.mem_cons_self
  obtain rfl := Finset.mem_singleton.mp hit
  rfl

theorem Supply.more (src : Supply g x i f as) (fresh : i ∉ g.inbox x)
    (miss : ¬ g.dag.past i ⊆ g.inbox x) : 2 ≤ as.length := by
  rw [src.length]
  obtain ⟨j,hj,out⟩ := Finset.not_subset.mp miss
  exact Finset.one_lt_card_iff.mpr
    ⟨j,i,Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem hj),out⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_self ..),fresh⟩,
      (g.dag.ranked hj).ne⟩

theorem Supply.chain (src : Supply g x i f as) (known : i ∈ g.seen) :
    ∃ is, Chain g (g.inbox x) is ((g.receive x i).inbox x) ∧
      as = (packets g is).map (CatchUp.moveItem f) ∧ is.length = (gap g x i).card := by
  obtain ⟨is,top,rfl⟩ := src
  refine ⟨is,?_,rfl,by rw [← top.listed,List.toFinset_card_of_nodup top.nodup]⟩
  apply chain_of_order (g := g) ((g.receive x i).sub x) ((g.receive x i).localClosed x)
    (g.localClosed x) top.order top.nodup
  · intro j hj
    have mem : j ∈ gap g x i := top.listed ▸ List.mem_toFinset.mpr hj
    exact (Finset.mem_sdiff.mp mem).2
  rw [top.listed,History.receive_inbox g x i known]
  ext j
  simp only [gap,Finset.mem_union,Finset.mem_sdiff]
  tauto

open Head.LocalName HistoryPull HistoryPull.Named in
theorem from_history {Sig : Type} {st : Ledger.State (Fin M)}
    {cert : Fin M → Head.Archive (Fin M) Sig} {hs : List (Head.Decode.Header (Fin M))}
    {sign : Head.Sign (Fin M) Sig} {D : Directory (Fin M) Sig} {done : Ptr (Fin M) → Bool}
    {db : Metadata M} (ok : Verified sign st hs cert D)
    (old : Processed ok.atlas done (st.hist.inbox x))
    (known : i ∈ st.hist.seen) (available : ∃ p, D.load (.inl (address st i)) = some p)
    (good : Stamped st db) (addr : Name (Fin M) → Nat) :
    let z := ok.run done (.inl (address st i))
    Supply st.hist x i (addr ∘ address st) (payload (localize db addr) z) := by
  obtain ⟨top,eq⟩ := ok.input old known available (addr ∘ address st)
    (localize db addr) (good.attach addr known)
  exact ⟨_,top,eq⟩

end BeeKEMVariants.Dynamic.Maintained
