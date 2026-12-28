module

public import Proofs.BeeKEM.Security.VarySample
public import Proofs.BeeKEM.Security.LiveFlexEnd

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def raw (x : Draw P m q h) (i : Slot q) (l : Fin h) : P.DK :=
  P.share (Derived.tags x i) (x.1 (focus i l)).2

def matrix (x : Draw P m q h) (a : Grid P q h) (start : Nat) : Grid P q h :=
  fun s ↦ if s.val < start then a s else raw x s

def blend (x : Draw P m q h) (a : Grid P q h) (i : Slot q) (d : Fin h → P.DK) :
    Grid P q h :=
  Function.update (matrix x a i.val) i d

def selected (x : Sample P n m q h) (d : Fin h → P.DK) (cut : Nat) (l : Fin h) : P.DK :=
  if l.val < cut then d l else P.share x.1.1.1.1.1 (x.1.2 l).1.2

theorem blend_eq (K : Keys P) (i : Slot q) (x : Sample P n m q h)
    (a : Grid P q h) (d : Fin h → P.DK) (s c : Nat)
    (range : i.val ≤ s ∧ s ≤ i.val+1) (now : c = if i.val < s then h else 0) :
    blend x.1.1.2.1.1 a i (selected x d c) =
      matrix (world K i x) (Function.update a i d) s := by
  funext u
  by_cases eq : u = i
  · subst u
    rw [blend, Function.update_self, matrix, Function.update_self]
    funext l
    by_cases lt : i.val < s
    · simp only [selected, now, lt, l.isLt, ↓reduceIte]
    · simp only [selected, now, lt, ↓reduceIte, Nat.not_lt_zero, raw, Derived.tags, row_now,
        name_now]
  · have ne := (mt Fin.ext eq)
    rw [blend, Function.update_of_ne eq, matrix, matrix, Function.update_of_ne eq]
    by_cases lt : u.val < i.val
    · rw [ite_eq_left lt, ite_eq_left (lt.trans_le range.1)]
    · have later : i < u := Fin.lt_def.mpr (by omega)
      rw [ite_eq_right lt, ite_eq_right (show ¬ u.val < s by omega)]
      funext l
      rw [raw, raw, Derived.tags, Derived.tags, row_else K i x eq, name_later K i x later]

variable (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pad : Bits n)

def evaluate (I : Public.Inputs (User m) P) (t : Slot q → P.PK)
    (a : Grid P q h) (p : Position.Prefix (Bits n) (q+1)) (b : Bool) : Bool :=
  verdict k (FlexEnd.run hh pad enc b ((clip I).tree (A t) k) (a, p))

def full (s : Nat) (b : Bool) (w : Reserve P n m q h) : Bool :=
  let x := w.1.1.1
  evaluate hh k A enc pad (stage hh fill x s) (Derived.tags x) (matrix x w.2 s) w.1.1.2 b

def programs : Flex.Cells P (Reserve P n m q h) n h (count m q h) (q+1) :=
  fun i b ↦ {
    fill := fill
    observe := fun pool w aux vs d ↦
      let x := w.1.1.1
      evaluate hh k A enc pad (render hh fill i pool x vs)
        (Function.update (Derived.tags x) i aux) (blend x w.2 i d) w.1.1.2 b }

theorem run_eq (K : Keys P) (i : Slot q) (b : Bool) (w : Trial P n m q h) (s c : Nat)
    (range : i.val ≤ s ∧ s ≤ i.val+1) (now : c = if i.val < s then h else 0) :
    (programs hh fill k A enc pad i b).run c w =
      full hh fill k A enc pad s b (refreshAt K i w) := by
  let x := strip w
  let a := w.1.1.1.2.2
  change evaluate hh k A enc pad (render hh fill i x.2 x.1.1.2.1.1 (given fill x c))
    (Function.update (Derived.tags x.1.1.2.1.1) i x.1.1.1.1.1)
    (blend x.1.1.2.1.1 a i (selected x w.2 c)) x.1.1.2.1.2 b = _
  rw [render_eq hh K fill i x s c range now, Derived.tags_eq K, blend_eq K i x a w.2 s c range now]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Varying
