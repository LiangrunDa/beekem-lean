module

public import Proofs.BeeKEM.Security.SelectRefresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Mask m q)

def rebuild (i : Slot q) (side : Draw P m q h) (pool : Index m q h → P.PK)
    (vs : Fin h → Version P) : Table P m q h :=
  fun a ↦ Sum.elim (table side) (Sum.elim pool (fun l ↦ (vs l).focus)) (fromSlot M i a)

theorem rebuild_same {j : Slot q} (side : Draw P m q h) (pool : Index m q h → P.PK)
    {vs us : Fin h → Version P} (foc : ∀ r, (vs r).focus = (us r).focus) :
    rebuild M j side pool vs = rebuild M j side pool us := by
  funext a
  unfold rebuild
  cases fromSlot M j a with
  | inl => rfl
  | inr v => cases v with
    | inl => rfl
    | inr l => exact foc l

variable (K : Keys P) (i : Slot q) (x : Sample P n m q h)

theorem row_now : (world M K i x).2 i = (x.1.1.1.1, fun l ↦ (x.1.2 l).2) := by
  simp [world, refresh, parts]

theorem row_else {s : Slot q} (ne : s ≠ i) : (world M K i x).2 s = x.1.1.2.1.1.2 s := by
  simp [world, refresh, ne]

theorem name_now (active : M.row i = true) (l : Fin h) :
    (world M K i x).1 (focus i l) = (x.1.2 l).1 :=
  assign_now M i _ l active

theorem name_old {a : Address m q h} (ok : old i a) (marked : M.mark a = true) :
    table (world M K i x) a = x.2 (code m q h a) := by
  rw [table, world, refresh]
  dsimp only
  rw [assign_old M i _ ok marked]
  rfl

theorem name_keep {s : Slot q} (retained : ¬ (s < i ∧ M.row s = true)) (ne : s ≠ i) (l : Fin h) :
    (world M K i x).1 (focus s l) = x.1.1.2.1.1.1 (focus s l) := by
  by_cases lt : i < s
  · exact assign_later M lt _ l
  · have off : M.row s = false := Bool.eq_false_iff.mpr fun on ↦
      retained ⟨lt_of_le_of_ne (not_lt.mp lt) ne, on⟩
    exact assign_keep M i _ (a := focus s l) off

theorem cells_now (active : M.row i = true) :
    cells (table (world M K i x)) (world M K i x) i = x.1.2 := by
  funext l
  simp only [cells, table, name_now M K i x active, row_now]

theorem rebuild_eq (fill : P.SK) (cut : Nat) :
    rebuild M i x.1.1.2.1.1 x.2 (given fill x cut) = table (world M K i x) := by
  funext a
  simp only [rebuild, focus_given, table, world, refresh, assign, parts]
  cases fromSlot M i a with
  | inl => rfl
  | inr t => cases t <;> rfl

end Proofs.BeeKEM.Security.Live.Wide.Select
