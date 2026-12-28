module

public import Proofs.BeeKEM.Security.WideRefresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Cells (P : Suite) (m q h : Nat) := Fin h → Batch.Pool.Local P (count m q h)

def cells (tab : Table P m q h) (x : Draw P m q h) (s : Slot q) : Cells P m q h :=
  fun l ↦ ((tab (focus s l), (x.1 (focus s l)).2), (x.2 s).2 l)

def emit (fill : P.SK) (a : Batch.Pair P) (reg : Index m q h → P.PK)
    (c : Cells P m q h) (cut : Nat) : Fin h → Version P :=
  frames fill a (Batch.Pool.place fill reg c) cut

def bulk (fill : P.SK) (x : Draw P m q h) (start : Nat) (s : Slot q) : Fin h → Version P :=
  emit fill (root x s) (allKeys (table x)) (cells (table x) x s) (if s.val < start then h else 0)

def rebuild (i : Slot q) (side : Draw P m q h) (pool : Index m q h → P.PK)
    (vs : Fin h → Version P) : Table P m q h :=
  fun a ↦ Sum.elim (table side) (Sum.elim pool (fun l ↦ (vs l).focus)) (use i a)

def given (fill : P.SK) (x : Sample P n m q h) (cut : Nat) :=
  emit fill x.1.1.1.1.2 x.2 x.1.2 cut

variable (K : Keys P) (i : Slot q) (x : Sample P n m q h)

theorem row_now : (world K i x).2 i = (x.1.1.1.1, fun l ↦ (x.1.2 l).2) := by
  simp [world, refresh, parts]

theorem row_else {s : Slot q} (ne : s ≠ i) : (world K i x).2 s = x.1.1.2.1.1.2 s := by
  simp [world, refresh, ne]

theorem name_now (l : Fin h) : (world K i x).1 (focus i l) = (x.1.2 l).1 :=
  merge_focus i _ l

theorem name_old {a : Address m q h} (ok : old i a) :
    table (world K i x) a = x.2 (code m q h a) := by
  rw [table, world, refresh]
  dsimp only
  rw [merge_old i _ ok]
  rfl

theorem name_later {s : Slot q} (lt : i < s) (l : Fin h) :
    (world K i x).1 (focus s l) = x.1.1.2.1.1.1 (focus s l) :=
  merge_later lt _ l

theorem cells_now : cells (table (world K i x)) (world K i x) i = x.1.2 := by
  funext l
  simp only [cells, table, name_now, row_now]

theorem focus_given (fill : P.SK) (cut : Nat) (l : Fin h) :
    (given fill x cut l).focus = (x.1.2 l).1.1 := by
  unfold given emit frames
  dsimp only
  split <;> rfl

theorem rebuild_eq (fill : P.SK) (cut : Nat) :
    rebuild i x.1.1.2.1.1 x.2 (given fill x cut) = table (world K i x) := by
  funext a
  simp only [rebuild, focus_given, table, world, refresh, merge, parts]
  cases use i a with
  | inl => rfl
  | inr t => cases t <;> rfl

end Proofs.BeeKEM.Security.Live.Wide
