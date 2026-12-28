module

public import Proofs.BeeKEM.Security.WideRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def rest (fill : P.SK) (i : Slot q) (tab : Table P m q h) (side : Draw P m q h)
    (s : Slot q) : Fin h → Version P :=
  emit fill (root side s) (allKeys tab) (cells tab side s) (if s < i then h else 0)

theorem emit_filled (fill : P.SK) (a : Batch.Pair P) (reg : Index m q h → P.PK)
    (c d : Cells P m q h) (pk : ∀ l, (c l).1.1 = (d l).1.1)
    (extra : ∀ l, (c l).2 = (d l).2) :
    emit fill a reg c h = emit fill a reg d h := by
  funext l
  simp only [emit, frames, l.isLt, ↓reduceIte]
  have par : (parent a (Batch.Pool.place fill reg c) l).1 =
      (parent a (Batch.Pool.place fill reg d) l).1 := by
    unfold parent
    split
    · exact pk _
    · rfl
  rw [par]
  simp only [frame, Batch.Pool.place, Batch.view, Batch.derived, Bool.false_eq_true,
    ↓reduceIte, pk, extra]

theorem rest_eq (K : Keys P) (fill : P.SK) (i : Slot q) (x : Sample P n m q h)
    {s : Slot q} (ne : s ≠ i) (start : Nat) (cut : i.val ≤ start ∧ start ≤ i.val + 1) :
    rest fill i (table (world K i x)) x.1.1.2.1.1 s = bulk fill (world K i x) start s := by
  have same : s.val < start ↔ s < i := by
    have neq : s.val ≠ i.val := fun h ↦ ne (Fin.ext h)
    change s.val < start ↔ s.val < i.val
    omega
  simp only [rest, bulk, root, row_else K i x ne, same]
  split
  · apply emit_filled
    · exact fun _ ↦ rfl
    · intro l
      simp only [cells, row_else K i x ne]
  · rename_i ge
    have lt := lt_of_le_of_ne (not_lt.mp ge) (Ne.symm ne)
    have eq : cells (table (world K i x)) x.1.1.2.1.1 s =
        cells (table (world K i x)) (world K i x) s := by
      funext l
      simp only [cells, row_else K i x ne, name_later K i x lt]
    rw [eq]

end Proofs.BeeKEM.Security.Live.Wide
