module

public import Proofs.BeeKEM.Security.WideScore
public import Proofs.BeeKEM.Security.WavePoolBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def answers (e : P.SK ↪ Bits n) (side : Draw P m q h) (j : Slot q) (z : Bits n) :
    Slot q → Bits n :=
  fun s ↦ if s = j then z else values e side s

def program (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (i j : Slot q) (b : Bool) : Batch.Pool.Delivery P (Side P n m q h) n h (count m q h) where
  encode := e
  fill := fill
  observe pool side _ _ vs z :=
    let vals := answers e side.1.1 j z
    let candidate := if j = i then z else if b then vals i else side.2
    score k A (render hh fill j pool side.1.1 vs) i side.1.2 (e fill) candidate vals

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (K : Keys P) (i j : Slot q) (x : Sample P n m q h)

theorem score_congr (I : Public.Inputs (User m) P) (t : Position.Prefix (Bits n) (q+1))
    (pad z : Bits n) {v w : Slot q → Bits n} (eq : ∀ s, s ≠ i → v s = w s) :
    score k A I i t pad z v = score k A I i t pad z w := by
  unfold score
  congr 2
  funext p _
  split
  · rfl
  · exact eq _ (by assumption)

theorem values_now : values e (world K j x) j = e x.1.1.1.1.2.2 := by
  rw [values, root, row_now]

theorem values_else {s : Slot q} (ne : s ≠ j) :
    values e (world K j x) s = values e x.1.1.2.1.1 s := by
  rw [values, root, row_else K j x ne]
  rfl

theorem answers_eq : answers e x.1.1.2.1.1 j (e x.1.1.1.1.2.2) = values e (world K j x) := by
  funext s
  rw [answers]
  split
  · rename_i eq
    subst s
    exact (values_now e K j x).symm
  · rename_i ne
    exact (values_else e K j x ne).symm

theorem earlier {start cut : Nat} (ne : j ≠ i) (b : Bool)
    (range : j.val ≤ start ∧ start ≤ j.val+1)
    (now : cut = if j.val < start then h else 0) :
    (program hh e fill k A i j b).run cut true x =
      accept hh e fill k A i start b (scene K j false x) := by
  change score k A (render hh fill j x.2 x.1.1.2.1.1 (given fill x cut)) i x.1.1.2.1.2
    (e fill) (if j = i then _ else if b then answers e x.1.1.2.1.1 j (e x.1.1.1.1.2.2) i
      else x.1.1.2.2) (answers e x.1.1.2.1.1 j (e x.1.1.1.1.2.2)) = _
  rw [render_eq hh K fill j x start cut range now, ite_eq_right ne, answers_eq]
  rfl

theorem diagonal (b : Bool) :
    (program hh e fill k A i i true).run 0 b x =
      accept hh e fill k A i i.val b (scene K i true x) := by
  let z := if b then e x.1.1.1.1.2.2 else x.1.1.1.2
  change score k A (render hh fill i x.2 x.1.1.2.1.1 (given fill x 0)) i x.1.1.2.1.2
    (e fill) (if i = i then z else if true then answers e x.1.1.2.1.1 i z i else x.1.1.2.2)
    (answers e x.1.1.2.1.1 i z) = _
  rw [ite_eq_left rfl, render_eq hh K fill i x i.val 0 (by omega) (by simp)]
  simp only [accept, scene, values_now, ↓reduceIte]
  apply score_congr
  intro s ne
  rw [answers, ite_eq_right ne, values_else e K i x ne]

end Proofs.BeeKEM.Security.Live.Wide
