module

public import Proofs.BeeKEMVariants.D1.Index.TreePredecessor
public import Proofs.BeeKEMVariants.D1.Index.TreeOnline
public import Proofs.BeeKEMVariants.D1.Tables.RosterReverse

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree.Fast

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

abbrev Table (M : Nat) := Links.Table (Key M) (Option (Fin M))

variable {M : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
  {a : Item M} {idx : Range.Index} {f : Generation (Key M)}
  {e : Edit M} {next : Table M} {xs : List (Key M)}

def slot (k : Key M) : Option (Fin M) := some (user k)

abbrev Path (next : Table M) (xs : List (Key M)) :=
  Links.Follows slot next none xs

theorem unique (g : Variants.C1.History (Fin M)) (s : View) :
    Links.Unique slot none (rows g s) := by
  apply List.nodup_cons.mpr
  refine ⟨by simp [slot], (HotRoster.sorted g s).nodup.map_on ?_⟩
  intro x hx y hy eq
  have same : user x = user y := Option.some.inj eq
  have a := ((rows_mem x).mp hx).2
  have b := ((rows_mem y).mp hy).2
  rw [same] at a
  exact (key_eq_iff x (stamp y) (user y)).mpr ⟨a.symm.trans b, same⟩

structure Linked (f : Generation (Key M)) (next : Table M)
    (g : Variants.C1.History (Fin M)) (s : View) : Prop where
  tree : Matches f g s
  path : Path next (rows g s)

theorem seed (g : Variants.C1.History (Fin M)) (s : View) (old : Table M) (tag : Nat) :
    Linked ⟨tag, (build (rows g s)).1⟩ (Links.wire slot old none (rows g s)).1 g s :=
  ⟨⟨build_valid (HotRoster.sorted g s), (build_spec _).2.1⟩, Links.wire_path (unique g s) old⟩

def patch (f : Generation (Key M)) (next : Table M) : Edit M → Table M × Nat
  | .keep => (next, 1)
  | .drop k =>
    let hit := Links.seek slot k none f.root
    (Links.unlink slot next hit.1 k, hit.2 + 1)
  | .add k =>
    let hit := Links.seek slot k none f.root
    (Links.linkIn slot next hit.1 k, hit.2 + 2)

theorem patch_cost (before : Matches f g s) (next : Table M) (e : Edit M) :
    (patch f next e).2 ≤ levels f.root.size + 2 := by
  cases e with
  | keep =>
    change 1 ≤ levels f.root.size + 2
    omega
  | drop k =>
    have cost := Links.seek_cost slot k none before.valid
    simp only [patch]
    omega
  | add k =>
    have cost := Links.seek_cost slot k none before.valid
    simp only [patch]
    omega

theorem patch_path (before : Linked f next g s) (ok : Edit.Compatible (binding g s) e)
    (effect : e.apply (rows g s) = rows h t) :
    Path (patch f next e).1 (rows h t) := by
  cases e with
  | keep =>
    rw [← effect]
    exact before.path
  | add k =>
    have uniq := unique h t
    rw [← effect] at uniq ⊢
    simp only [patch, (Links.seek_spec slot k none before.tree.valid.order).1, before.tree.listed]
    exact Links.linkIn_sorted before.path (unique g s) uniq
  | drop k =>
    have mem : k ∈ rows g s := (binding_at (stamp k)).mp ok
    rw [← effect]
    simp only [patch, (Links.seek_spec slot k none before.tree.valid.order).1, before.tree.listed]
    exact Links.unlink_sorted before.path (unique g s) (HotRoster.sorted _ _) mem

def front (f : Generation (Key M)) (next : Table M) (p : Nat) :=
  Links.read slot (eligible p) next none (f.root.size + 1)

theorem front_spec (before : Linked f next g s) (p : Nat) :
    (front f next p).1 = (collect (eligible p) f.root).1 ∧
      (front f next p).2 = (front f next p).1.length + 1 := by
  have room : (rows g s).length < f.root.size + 1 := by
    rw [← before.tree.listed, keys_size before.tree.valid.bal]
    exact Nat.lt_succ_self _
  rw [front, Links.read_path before.path _ room, collect_eq, before.tree.listed]
  exact ⟨rfl, rfl⟩

end BeeKEMVariants.Dynamic.RosterTree.Fast
