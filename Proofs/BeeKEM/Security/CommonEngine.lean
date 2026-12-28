module

public import Proofs.BeeKEM.Security.SelectGrid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

structure Component (m q : Nat) where
  mask : Mask m q
  test : Transcript (User m) → Bool

def Component.Accept (F : Component m q) (t : Transcript (User m)) : Prop := F.test t = true

def cut (q : Nat) (b : Bool) := if b then 0 else q+1

variable (F : Component m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def tree (tab : Table P m q h) (bk : Book P) (I : Public.Inputs (User m) P)
    (B : Player P n m) (a : Plain.Grid n q h) : ReadTree (Bits n) (Transcript (User m)) :=
  let T := (expose fill bk (Plain.clip q h I)).tree (monitor F.mask tab bk B) k
  T.fill (Plain.read hh pad a)

def execute (tab : Table P m q h) (bk : Book P) (I : Public.Inputs (User m) P)
    (B : Player P n m) (a : Plain.Grid n q h) (p : Position.Prefix (Bits n) (q+1)) (b : Bool) : Bool :=
  F.test ((tree F hh fill k pad tab bk I B a).eval
    (ReadTree.cut (cut q b) (Position.extend p pad)))

def full (s : Nat) (b : Bool) (w : Plain.Reserve P n m q h) : Bool :=
  let x := w.1.1.1
  let M := F.mask
  execute F hh fill k pad (table x) (book M x) (stage M hh fill x s)
    (A (Derived.tags x)) (matrix g M x w.2 s) w.1.1.2 b

def observe (j : Slot q) (b : Bool) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (B : Player P n m) (vs : Fin h → Version P) (d : Fin h → Bits n) : Bool :=
  let x := w.1.1.1
  let M := F.mask
  execute F hh fill k pad (rebuild M j x pool vs) (book M x) (render M hh fill j pool x vs)
    B (blend g M x w.2 j d) w.1.1.2 b

def fresh (K : Keys P) (j : Slot q) (x : Sample P n m q h) (a : Plain.Grid n q h)
    (d : Fin h → Bits n) : Plain.Reserve P n m q h :=
  (scene F.mask K j x, Function.update a j d)

theorem active_run (K : Keys P) (j : Slot q) (active : F.mask.row j = true)
    (b : Bool) (x : Sample P n m q h) (a : Plain.Grid n q h) (d : Fin h → Bits n) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    observe F hh g fill k pad j b x.2 (x.1.1.2,a)
      (A (Function.update (Derived.tags x.1.1.2.1.1) j x.1.1.1.1.1))
      (given fill x c) (pick g x d c) =
      full F hh g fill k A pad s b (fresh F K j x a d) := by
  let M := F.mask
  simp only [observe, fresh, full, scene, book_same]
  rw [render_eq M hh K fill j x s c active range now,
    rebuild_eq M K j x fill c, blend_eq g M K j x active a d s c range now, tags_eq M K j x]

theorem idle_run (j : Slot q) (off : F.mask.row j = false)
    (b : Bool) (w : Plain.Reserve P n m q h) (s : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1) :
    full F hh g fill k A pad j.val b w = full F hh g fill k A pad s b w := by
  rcases show s = j.val ∨ s = j.val+1 by omega with rfl | rfl
  · rfl
  · simp only [full, stage_idle _ j hh fill _ off, matrix_idle g _ j _ _ off]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable def prob (S : Sources P Unit) (s : Nat) (b : Bool) : ℝ :=
  (Plain.reserve S n m q h).real {w | full F hh g fill k A pad s b w = true}

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
