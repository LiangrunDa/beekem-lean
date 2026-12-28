module

public import Proofs.BeeKEM.Security.PlainSeparate
public import Proofs.BeeKEM.Security.LiveFlexPosition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Later (Book book expose known book_eq)

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (pad : Bits n) (i : Slot q)

def monitor (bk : Book P i) : Player P n m :=
  Screen.player (known bk) A

def execute (bk : Book P i) (I : Public.Inputs (User m) P)
    (a : Grid n q h) (p : Position.Prefix (Bits n) (q+1)) (b : Bool) : Bool :=
  let T := (expose fill bk (clip q h I)).tree (monitor A i bk) k
  Screen.judge k i.val ((T.fill (read hh pad a)).eval
    (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend p pad)))

def replay (s : Nat) (b : Bool) (w : Reserve P n m q h) : Bool :=
  let x := w.1.1.1
  execute hh fill k A pad i (book hh i x) (stage hh fill x s)
    (matrix e x w.2 s) w.1.1.2 b

def full (s : Nat) (b : Bool) (w : Reserve P n m q h) : Bool :=
  replay hh e fill k A pad i (min s (i.val+1)) b w

def active (j : Slot q) (b : Bool) :
    Raw.Delivery P (Reserve P n m q h) n h (count m q h) where
  encode := e
  fill := fill
  observe pool w vs d :=
    let x := w.1.1.1
    execute hh fill k A pad i (book hh i x) (render hh fill j pool x vs)
      (blend e x w.2 j d) w.1.1.2 b

def idle (b : Bool) : Raw.Delivery P (Reserve P n m q h) n h (count m q h) where
  encode := e
  fill := fill
  observe _ w _ _ := replay hh e fill k A pad i (i.val+1) b w

def programs : Raw.Cells P (Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ if j ≤ i then active hh e fill k A pad i j b else idle hh e fill k A pad i b

theorem active_run (K : Keys P) {j : Slot q} (le : j ≤ i)
    (b : Bool) (w : Trial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    (programs hh e fill k A pad i j b).run c w =
      full hh e fill k A pad i s b (refreshAt K j w) := by
  let x := strip w
  let a := w.1.1.1.2.2
  rw [programs, ite_eq_left le]
  change execute hh fill k A pad i (book hh i x.1.1.2.1.1)
    (render hh fill j x.2 x.1.1.2.1.1 (given fill x c))
    (blend e x.1.1.2.1.1 a j (selected e x w.2 c)) x.1.1.2.1.2 b = _
  rw [render_eq hh K fill j x s c range now, blend_eq e K j x a w.2 s c range now,
    ← book_eq hh i K le x, full, min_eq_left (range.2.trans (Nat.succ_le_succ le))]
  rfl

theorem idle_run {j : Slot q} (lt : i < j) (b : Bool)
    (w : Trial P n m q h) (s c : Nat) (range : j.val ≤ s) :
    (programs hh e fill k A pad i j b).run c w =
      full hh e fill k A pad i s b w.1.1.1.2 := by
  rw [programs, ite_eq_right (not_le.mpr lt), full, min_eq_right (Nat.le_trans lt range)]
  rfl

theorem aligned (j : Slot q) (b : Bool) : (programs hh e fill k A pad i j b).Aligned := by
  rw [programs]
  split
  · intro l pool w vs us a d foc before except
    let bk := book hh i w.1.1.1
    have sep := separated e hh fill j w.1.1.1 pool w.2 pad bk l foc before except
    have eq := sep.tree
      (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad)) k (monitor A i bk)
    exact Public.Layer.Paired.map eq (Screen.judge k i.val)
  · exact fun _ _ _ _ _ _ _ _ _ _ ↦ .inl ⟨rfl,rfl⟩

theorem same (j : Slot q) (b : Bool) : (programs hh e fill k A pad i j b).encode = e := by
  rw [programs]
  split <;> rfl

end Proofs.BeeKEM.Security.Live.Wide.Plain
