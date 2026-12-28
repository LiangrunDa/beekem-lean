module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceHot

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Maintained

variable {g : Variants.C1.History (Fin M)} {s : View} {z : Site M} {x y : Fin M}
  {f : ℕ → ℕ}

def persons (g : Variants.C1.History (Fin M)) (s : View) :=
  (s.image fun j ↦ (g.event j).author) ∪ Head.targets g s

theorem persons_bound (g : Variants.C1.History (Fin M)) (s : View) :
    (persons g s).card ≤ 2*s.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Head.targets_card g s))

theorem persons_grow {h : Variants.C1.History (Fin M)} {t : View}
    (ext : g.Extends h) (sub : s ⊆ g.seen) (more : s ⊆ t) :
    persons g s ⊆ persons h t := by
  intro a ha
  rcases Finset.mem_union.mp ha with au|target
  · obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp au
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨j,more hj,by rw [ext.event _ (sub hj),eq]⟩)
  obtain ⟨j,hj,eq⟩ := Head.mem_targets.mp target
  exact Finset.mem_union_right _ (Head.mem_targets.mpr
    ⟨j,more hj,by rw [ext.event _ (sub hj),eq]⟩)

theorem active_person (a : Active g.dag g.event s y) : y ∈ persons g s := by
  obtain ⟨i,h,eq⟩ := Finset.mem_image.mp (Roster.mem_members.mpr a)
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Roster.roster_sub g s h,eq⟩)

theorem outside (ok : Good z g s x f) (absent : y ∉ persons g s) :
    z.source.count y = 0 ∧ z.source.addr y = f 0 ∧ D1Pool.locate z.store.pool y = none := by
  have clean : Threshold.removals g.event s y = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hi
    exact absent (Finset.mem_union_right _ (Head.mem_targets.mpr ⟨i,mem,hit⟩))
  have nil : ¬(rows g.event s y).Nonempty := by
    rintro ⟨i,hi⟩
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hi
    exact absent (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i,mem,Event.author_of_row hit⟩))
  rw [ok.count,ok.addr,HotRoster.drops,clean,Finset.card_empty,Function.comp_apply,
    HotRoster.last,latest,dite_eq_right nil]
  refine ⟨rfl,rfl,?_⟩
  have miss : D1Pool.read z.store.pool y = none :=
    congrFun ok.ready.pool.same y |>.trans
      (HotRoster.binding_none.mpr (fun a ↦ absent (active_person a)))
  cases hit : D1Pool.locate z.store.pool y with
  | none => rfl
  | some i =>
    obtain ⟨_,v,live⟩ := ok.ready.pool.past.exact.1.live _ _ hit
    simp [D1Pool.read,hit,live,D1Pool.Cell.value] at miss

structure Person (M : ℕ) where
  ref : D1Pool.Ref
  drops : ℕ
  last : ℕ
  next : Option (HotRoster.Key M)
  marked : ℕ

def Person.blank (M : ℕ) : Person M := ⟨⟨0,none⟩,0,0,none,0⟩

def Person.get (z : Site M) (y : Fin M) : Person M :=
  ⟨z.store.pool.refs y,z.source.count y,z.source.addr y,z.store.chain (some y),
    z.marks.cell y⟩

structure Image (ids : Finset (Fin M)) (m : ℕ) where
  pool : D1Pool.Header
  slots : Fin pool.cap → D1Pool.Cell (Fin M) ℕ × D1Pool.Links M
  person : ↥ids → Person M
  root : Option (Fin M)
  head : Option (HotRoster.Key M)
  markEpoch : ℕ
  self : ℕ
  packed : Range.Program.Packed m (indexWidth m)

def pack (z : Site M) (ids : Finset (Fin M)) (ok : Range.Index.Built z.source.index) :
    Image ids z.source.index.n :=
  ⟨z.store.pool.h,fun i ↦ (z.store.pool.node i.val,z.store.memory i.val),
    fun y ↦ Person.get z y.val,D1Pool.root z.store.tree.root,z.store.chain none,
    z.marks.epoch,z.source.self,Range.Program.encode ok (index_width _)⟩

variable {ids : Finset (Fin M)} {m : ℕ}

def Image.lookup (im : Image ids m) (u : Fin M) : Person M :=
  if h : u ∈ ids then im.person ⟨u,h⟩ else Person.blank M

def Image.table (im : Image ids m) : D1Pool.Table M :=
  ⟨im.pool,fun y ↦ (im.lookup y).ref,
    fun i ↦ if lt : i < im.pool.cap then (im.slots ⟨i,lt⟩).1 else .hole none⟩

def Image.fields (im : Image ids m) : D1Pool.Memory M :=
  fun i ↦ if lt : i < im.pool.cap then (im.slots ⟨i,lt⟩).2 else ⟨0,none,none⟩

def Image.next (im : Image ids m) : RosterTree.Fast.Table M
  | none => im.head
  | some u => (im.lookup u).next

end BeeKEMVariants.Dynamic.Space
