module

public import Proofs.BeeKEM.Security.SelectPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev MapKey (P : Suite) (n : Nat) := P.PK → P.SK → Bits n

def plain (e : P.SK ↪ Bits n) : MapKey P n := fun _ s ↦ e s
def derived (enc : P.DK → Bits n) : MapKey P n := fun p s ↦ enc (P.share p s)

def Matches (g : MapKey P n) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) :=
  ∀ x op s, f x op (e s) = g (Derived.tags x (Repeated.slot q op)) s

theorem plain_matches (e : P.SK ↪ Bits n) :
    Matches (m := m) (q := q) (h := h) (plain e) e Data.unchanged := fun _ _ _ ↦ rfl

theorem derived_matches {e : P.SK ↪ Bits n} {decode : Bits n → P.SK}
    (enc : P.DK → Bits n) (parse : Function.LeftInverse decode e) :
    Matches (m := m) (q := q) (h := h) (derived enc) e (Derived.transform enc decode) :=
  Derived.transform_eq enc parse

variable (g : MapKey P n) (M : Mask m q)

def raw (x : Draw P m q h) (i : Slot q) (l : Fin h) : Bits n :=
  g (Derived.tags x i) (x.1 (focus i l)).2

def matrix (x : Draw P m q h) (a : Plain.Grid n q h) (start : Nat) : Plain.Grid n q h :=
  fun s ↦ if s.val < start ∧ M.row s = true then a s else raw g x s

def blend (x : Draw P m q h) (a : Plain.Grid n q h) (i : Slot q) (d : Fin h → Bits n) :
    Plain.Grid n q h :=
  Function.update (matrix g M x a i.val) i d

def pick (x : Sample P n m q h) (d : Fin h → Bits n) (cut : Nat) (l : Fin h) : Bits n :=
  if l.val < cut then d l else g x.1.1.1.1.1 (x.1.2 l).1.2

variable (K : Keys P) (i : Slot q) (x : Sample P n m q h)

theorem tags_eq :
    Function.update (Derived.tags x.1.1.2.1.1) i x.1.1.1.1.1 = Derived.tags (world M K i x) := by
  funext s
  by_cases eq : s = i
  · subst s
    rw [Function.update_self, Derived.tags, row_now]
  · rw [Function.update_of_ne eq, Derived.tags, Derived.tags, row_else M K i x eq]

theorem blend_eq (active : M.row i = true) (a : Plain.Grid n q h)
    (d : Fin h → Bits n) (s c : Nat) (range : i.val ≤ s ∧ s ≤ i.val+1)
    (now : c = if i.val < s then h else 0) :
    blend g M x.1.1.2.1.1 a i (pick g x d c) =
      matrix g M (world M K i x) (Function.update a i d) s := by
  funext u
  by_cases eq : u = i
  · subst u
    rw [blend, Function.update_self, matrix, Function.update_self]
    funext l
    by_cases lt : i.val < s
    · simp only [pick, now, lt, active, l.isLt, true_and, ↓reduceIte]
    · simp only [pick, now, lt, false_and, ↓reduceIte, Nat.not_lt_zero, raw, Derived.tags,
        row_now, name_now M K i x active]
  · have ne := mt Fin.ext eq
    have same : u.val < s ↔ u < i := by rw [Fin.lt_def]; omega
    rw [blend, Function.update_of_ne eq, matrix, matrix, Function.update_of_ne eq]
    simp only [same, ← Fin.lt_def]
    split
    · rfl
    · rename_i kept
      funext l
      rw [raw, raw, Derived.tags, Derived.tags, row_else M K i x eq, name_keep M K i x kept eq]

theorem matrix_idle (x : Draw P m q h) (a : Plain.Grid n q h) (off : M.row i = false) :
    matrix g M x a (i.val+1) = matrix g M x a i.val := by
  funext s
  by_cases eq : s = i
  · subst s
    simp [matrix, off]
  · have ne := mt Fin.ext eq
    have same : s.val < i.val + 1 ↔ s.val < i.val := by omega
    simp only [matrix, same]

theorem stage_idle (hh : 0 < h) (fill : P.SK) (x : Draw P m q h) (off : M.row i = false) :
    stage M hh fill x (i.val+1) = stage M hh fill x i.val := by
  apply congrArg (machine M hh (table x))
  funext s
  by_cases eq : s = i
  · subst s
    simp [bulk, off]
  · have ne := mt Fin.ext eq
    have same : s.val < i.val + 1 ↔ s.val < i.val := by omega
    simp only [bulk, same]

end Proofs.BeeKEM.Security.Live.Wide.Select
