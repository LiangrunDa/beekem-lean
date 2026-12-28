module

public import Proofs.BeeKEM.Security.CommonVisibleExpression

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute

open IdealSecret
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Compile (Source)
open Route.Meter (Picker ignoreTag rawPicker)
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Route.Meter (Dispatch)

abbrev First (J : Type) {m : Nat} (u : User m) := J ⊕ {v : User m // v < u}
abbrev Prior (J : Type) (m h : Nat) {q : Nat} (i : Slot q) :=
  J ⊕ User m ⊕ ({j : Slot q // j < i} × Fin h)

structure Code (I J : Type) (m q h L s : Nat) where
  initial : (u : User m) → Vector {e : Expr I (First J u) // e.nodes ≤ s} L
  update : (i : Slot q) → Vector {e : Expr I (Prior J m h i) // e.nodes ≤ s} L
  fallback : Fin L

namespace Code

variable {I J : Type} {s u : Nat} (B : Code I J m q h L s) (T : Tests P I)
    (tags : J → P.PK)

def rule (r : Fin L) : Rule P m q h where
  initial a old := Expr.value T (Sum.elim tags old) ((B.initial a).get r).val
  update i ids old := Expr.value T (Sum.elim tags (Sum.elim ids (fun j ↦ old j.1 j.2)))
    ((B.update i).get r).val

def catalog : Catalog P m q h L := ⟨B.rule T tags,B.fallback⟩

variable (t : Table P m q h)

def initialBit (r : Fin L) (a : User m) :=
  Expr.run T (Sum.elim tags (fun v ↦ t (init v.val))) ((B.initial a).get r).val

def rowBit (r : Fin L) (i : Slot q) :=
  Expr.run T (Sum.elim tags (Sum.elim (fun a ↦ t (init a))
    (fun j ↦ t (focus j.1.val j.2)))) ((B.update i).get r).val

def build : Builder (B.catalog T tags) := fun t ↦
  Source.byBits (B.initialBit T tags t) (B.rowBit T tags t)
    (fun _ _ ↦ Expr.correct ..) (fun _ _ ↦ Expr.correct ..)

def price (m q s u : Nat) := Source.cache m q (Expr.unit u * s)

theorem within (ok : Cheap T u) :
    Bounded (B.build T tags) (price m q s u) := by
  intro t
  apply Source.byBits_within
  · exact fun r a ↦ Expr.run_steps T _ ok _ ((B.initial a).get r).property
  · exact fun r i ↦ Expr.run_steps T _ ok _ ((B.update i).get r).property

theorem price_poly {m q s u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ps : PolyBound s) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (s z) (u z)) :=
  let term := pu.add (PolyBound.const 8)
  Source.cache_poly pm pq (((term.add term).add (PolyBound.const 5)).mul ps)

end Code

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute
