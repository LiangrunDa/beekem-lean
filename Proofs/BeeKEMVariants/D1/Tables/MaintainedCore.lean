module

public import Proofs.BeeKEMVariants.D1.Machine.DirtyRun
public import Proofs.BeeKEMVariants.D1.Index.TreeRebuild
public import Proofs.BeeKEMVariants.D1.Tables.RosterCache
public import Proofs.BeeKEMVariants.D1.Tables.CatchUpLocal
public import Proofs.BeeKEMVariants.D1.Protocol.HomeRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

structure Site (M : Nat) where
  store : D1Dirty.Store M
  source : CatchUp.Source M
  marks : CatchUp.Marks M

def Site.capacity (z : Site M) := z.store.pool.h.cap

structure Good (z : Site M) (g : Variants.C1.History (Fin M))
    (s : View) (x : Fin M) (f : Nat → Nat) : Prop where
  ready : D1Dirty.Ready z.store g s z.capacity
  index : Range.Index.Represents g.dag g.event s z.source.index
  count : z.source.count = drops g s
  addr : z.source.addr = f ∘ last g s
  self : z.source.self = Threshold.tau g.dag g.event s x

variable {z : Site M}

def blank (M : Nat) (initialSlot : Nat) : Site M :=
  ⟨D1Dirty.seed [] (fun _ ↦ ⟨0,none,none⟩) (fun _ ↦ none),
   ⟨Range.Index.empty,fun _ ↦ 0,fun _ ↦ initialSlot,0⟩,CatchUp.Marks.empty M⟩

theorem start (g : Variants.C1.History (Fin M)) (x : Fin M) (f : Nat → Nat) :
    Good (blank M (f 0)) g ∅ x f := by
  obtain ⟨keys,_,count,addr,self,rep⟩ := initial g x
  have b := D1Dirty.seed_ready g ∅ (fun _ ↦ ⟨0,none,none⟩) (fun _ ↦ none)
  rw [keys] at b
  refine ⟨?_,rep,count.symm,?_,self.symm⟩
  · change D1Dirty.Ready _ _ _ (D1Dirty.seed [] (fun _ ↦ ⟨0,none,none⟩)
      (fun _ ↦ none) : D1Dirty.Store M).pool.h.cap
    rw [b.capacity]
    exact b
  rw [addr]
  rfl

theorem Good.source_eq (ok : Good z g s x f) :
    z.source = CatchUp.moveSource f (CatchUp.Source.load g s z.source.index x) := by
  change (⟨z.source.index,z.source.count,z.source.addr,z.source.self⟩ : CatchUp.Source M) = _
  rw [ok.count,ok.addr,ok.self]
  rfl

theorem Good.stable (ok : Good z g s x f) (ext : g.Extends h) (sub : s ⊆ g.seen) :
    Good z h s x f := by
  have r := ok.ready
  have keys := rows_stable ext sub
  have tree : RosterTree.Matches z.store.tree h s :=
    ⟨r.chain.tree.valid,r.chain.tree.listed.trans keys.symm⟩
  refine ⟨⟨⟨tree,?_,r.pool.synced,?_⟩,r.fields,⟨tree,?_⟩⟩,ok.index.stable ext sub,?_,?_,?_⟩
  · rw [keys]; exact r.pool.past
  · rw [binding_stable ext sub]; exact r.pool.same
  · rw [keys]; exact r.chain.path
  · rw [drops_stable ext sub]; exact ok.count
  · rw [last_stable ext sub]; exact ok.addr
  rw [Threshold.tau_stable ext sub]
  exact ok.self

def Site.current (z : Site M) := D1Pool.active z.store.pool z.source.addr

theorem Good.current (ok : Good z g s x f) (y : Fin M) :
    z.current y = (Roster.address g s y).map f := by
  rw [Site.current,ok.addr,← ok.ready.current y,D1Pool.active,D1Pool.active,Option.map_map]
  rfl

def Site.snapshot (z : Site M) := RosterTree.listAt z.store.tree z.source.addr

theorem Good.snapshot (ok : Good z g s x f) :
    z.snapshot.1 = (Stage.listAt g s).map f ∧
      z.snapshot.2 ≤ 4 * (Roster.roster g s).card + 3 := by
  obtain ⟨eq,cost⟩ := RosterTree.listAt_spec ok.ready.chain.tree
  rw [Site.snapshot,ok.addr]
  simp only [RosterTree.listAt,RosterTree.addresses_spec,HotRoster.read] at eq cost ⊢
  rw [← eq,List.map_map]
  exact ⟨rfl,cost⟩

end BeeKEMVariants.Dynamic.Maintained
