module

public import Proofs.BeeKEM.Security.LaterBook
public import Proofs.BeeKEM.Security.LiveFlexPosition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Varying

variable (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pad : Bits n) (i : Slot q)

def monitor (bk : Book P i) (t : Slot q → P.PK) : Player P n m :=
  Screen.player (known bk) (A t)

def execute (bk : Book P i) (I : Public.Inputs (User m) P) (t : Slot q → P.PK)
    (a : Grid P q h) (p : Position.Prefix (Bits n) (q+1)) (b : Bool) : Bool :=
  let T := (expose fill bk (clip I)).tree (monitor A i bk t) k
  Screen.judge k i.val ((T.fill (FlexEnd.value hh enc a)).eval
    (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend p pad)))

def replay (s : Nat) (b : Bool) (w : Reserve P n m q h) : Bool :=
  let x := w.1.1.1
  execute hh fill k A enc pad i (book hh i x) (stage hh fill x s)
    (Derived.tags x) (matrix x w.2 s) w.1.1.2 b

def full (s : Nat) (b : Bool) (w : Reserve P n m q h) : Bool :=
  replay hh fill k A enc pad i (min s (i.val+1)) b w

def active (j : Slot q) (b : Bool) :
    Flex.Delivery P (Reserve P n m q h) n h (count m q h) where
  fill := fill
  observe pool w aux vs d :=
    let x := w.1.1.1
    execute hh fill k A enc pad i (book hh i x) (render hh fill j pool x vs)
      (Function.update (Derived.tags x) j aux) (blend x w.2 j d) w.1.1.2 b

def idle (b : Bool) : Flex.Delivery P (Reserve P n m q h) n h (count m q h) where
  fill := fill
  observe _ w _ _ _ := replay hh fill k A enc pad i (i.val+1) b w

def programs : Flex.Cells P (Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ if j ≤ i then active hh fill k A enc pad i j b else idle hh fill k A enc pad i b

theorem active_run (K : Keys P) {j : Slot q} (le : j ≤ i)
    (b : Bool) (w : Varying.Trial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    (programs hh fill k A enc pad i j b).run c w =
      full hh fill k A enc pad i s b (refreshAt K j w) := by
  let x := strip w
  let a := w.1.1.1.2.2
  rw [programs, ite_eq_left le]
  change execute hh fill k A enc pad i (book hh i x.1.1.2.1.1)
    (render hh fill j x.2 x.1.1.2.1.1 (given fill x c))
    (Function.update (Derived.tags x.1.1.2.1.1) j x.1.1.1.1.1)
    (blend x.1.1.2.1.1 a j (selected x w.2 c)) x.1.1.2.1.2 b = _
  rw [render_eq hh K fill j x s c range now, Derived.tags_eq K, blend_eq K j x a w.2 s c range now,
    ← book_eq hh i K le x, full, min_eq_left (range.2.trans (Nat.succ_le_succ le))]
  rfl

theorem idle_run {j : Slot q} (lt : i < j) (b : Bool)
    (w : Varying.Trial P n m q h) (s c : Nat) (range : j.val ≤ s) :
    (programs hh fill k A enc pad i j b).run c w =
      full hh fill k A enc pad i s b w.1.1.1.2 := by
  rw [programs, ite_eq_right (not_le.mpr lt), full, min_eq_right (Nat.le_trans lt range)]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Later
