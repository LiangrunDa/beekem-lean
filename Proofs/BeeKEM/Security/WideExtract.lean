module

public import Proofs.BeeKEM.Security.WideOther

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def parentAt (a : Batch.Pair P) (c : Cells P m q h) (l : Fin h) : Batch.Pair P :=
  if hl : l.val + 1 < h then (c ⟨l.val+1, hl⟩).1 else a

def ciphertext (fill : P.SK) (a : Batch.Pair P) (c : Cells P m q h) (cut : Nat)
    (l : Fin h) (j : Index m q h) (p : P.PK) : P.CT :=
  if l.val < cut then P.enc ((c l).2.1 j) fill ((c l).2.2 j)
  else P.enc (P.share p (c l).1.2) (parentAt a c l).2 ((c l).2.2 j)

theorem extract_emit (fill : P.SK) (a : Batch.Pair P) (reg : Index m q h → P.PK)
    (c : Cells P m q h) (cut : Nat) (l : Fin h) (js : List (Index m q h)) :
    Batch.Pool.extract js (emit fill a reg c cut l) =
      ⟨(parentAt a c l).1, (c l).1.1,
        js.map fun j ↦ (reg j, ciphertext fill a c cut l j (reg j))⟩ := by
  have par : parent a (Batch.Pool.place fill reg c) l = parentAt a c l := by
    unfold parent parentAt
    split <;> rfl
  unfold emit frames
  rw [par]
  by_cases lt : l.val < cut <;>
    simp only [lt, ↓reduceIte, frame, Batch.Pool.extract_pack, Batch.view,
      Batch.Pool.place, Batch.encrypt, Batch.derived, Bool.false_eq_true, ciphertext]

theorem extract_congr (fill : P.SK) (a : Batch.Pair P) {p r : Index m q h → P.PK}
    (c : Cells P m q h) (cut : Nat) (l : Fin h) {js : List (Index m q h)}
    (eq : ∀ j ∈ js, p j = r j) :
    Batch.Pool.extract js (emit fill a p c cut l) =
      Batch.Pool.extract js (emit fill a r c cut l) := by
  rw [extract_emit, extract_emit]
  congr 1
  exact List.map_congr_left fun j mem ↦ by rw [eq j mem]

theorem pool_eq (K : Keys P) (i : Slot q) (x : Sample P n m q h) (p : P.PK) :
    let tab := table (world K i x)
    x.2 (recipient i tab p) = allKeys tab (recipient i tab p) := by
  intro tab
  unfold allKeys tab
  rw [name_old K i x (recipient_old i (table (world K i x)) p), Equiv.apply_symm_apply]

theorem extract_given (K : Keys P) (fill : P.SK) (i : Slot q) (x : Sample P n m q h)
    (start cut : Nat) (now : cut = if i.val < start then h else 0)
    (l : Fin h) (ps : List P.PK) :
    let js := ps.map (recipient i (table (world K i x)))
    Batch.Pool.extract js (given fill x cut l) =
      Batch.Pool.extract js (bulk fill (world K i x) start i l) := by
  intro js
  rw [bulk, cells_now, root, row_now, given, now]
  apply extract_congr
  intro j mem
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
  exact pool_eq _ _ _ _

end Proofs.BeeKEM.Security.Live.Wide
