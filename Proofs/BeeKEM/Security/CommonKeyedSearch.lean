module

public import Proofs.BeeKEM.Security.CommonKeyedPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

def view (N : Mask m q) (j : Slot q) (v : Input P n m q h) : Table P m q h :=
  rebuild N j v.side.1.1.1 v.pool v.frames

namespace Policy

abbrev Family (P : Suite) (m q h B : Nat) :=
  (Slot q → P.PK) → Policy P m q h B

variable (F : Family P m q h B) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q) (pad : Bits n)

def start : Search.Init (Coord m q) P n m q h B := fun _ _ _ _ _ ↦ false

def next : Search.Step (Coord m q) P n m q h B :=
  fun j b i v a c ↦ match c with
    | .inl u => (F v.tags).first (view (unpack a) j v) i u
    | .inr s =>
      let M := partialMask s (unpack a)
      let t := transcript M hh g fill k A pad j b v
      (F v.tags).row (view M j v) i s t.log

def search : Search (Coord m q) P n m q h (Size m q B) B :=
  Search.coords start (next F hh g fill k A pad) (m+1+(q+1))

def order : Coord m q → Nat
  | .inl u => u.val
  | .inr s => m+1+s.val

theorem order_lt (c : Coord m q) : order c < m+1+(q+1) := by
  cases c <;> simp only [order] <;> omega

variable (D : Policy P m q h B) (i : Fin B) (j : Slot q) (v : Input P n m q h)

theorem first_eq {u : User m} {N W : Mask m q}
    (prev : ∀ a < u, N.initial a = W.initial a) :
    D.first (view N j v) i u = D.first (view W j v) i u := by
  apply congrArg (D.initial i u)
  funext a
  have eq : N.mark (init a.val : Address m q h) = W.mark (init a.val : Address m q h) := prev _ a.property
  simp only [view,rebuild,fromSlot,eq]

theorem row_eq {s : Slot q} {N W : Mask m q} {xs ys : List (Query (User m))}
    (same : Before s N W) (log : throughRow s xs = throughRow s ys) :
    D.row (view N j v) i s xs = D.row (view W j v) i s ys := by
  unfold row
  rw [D.causal s xs ys log]
  congr 1
  · funext u
    exact same.tab_eq j v (a := init u) trivial
  · funext a l
    exact same.tab_eq j v (a := focus a.val l) a.property

end Policy

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
