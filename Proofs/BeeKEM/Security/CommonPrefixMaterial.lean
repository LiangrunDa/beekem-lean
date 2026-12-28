module

public import Proofs.BeeKEM.Security.CommonAdaptiveInputs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

structure Material (P : Suite) where
  pair : Nat → Batch.Pair P
  dummy : Nat → P.PK
  coins : Nat → P.PK → P.Coins

namespace Material

variable {U : Type} [DecidableEq U] (w : Material P)

def asTape : Tape P where
  key l := (w.pair l).1
  dummy := w.dummy
  coins := w.coins

def up (l : Nat) (peers : List P.PK) (below : Batch.Pair P × Patch P) :
    Batch.Pair P × Patch P :=
  let a := below.1
  let b := w.pair l
  let targets := Version.targets (w.dummy l) peers
  let box := Version.wrap a.1 a.2 b.1 b.2 targets (w.coins l)
  (b, ⟨below.2.personal, box :: below.2.layers⟩)

def calculate (u : U) : Tree U P → Batch.Pair P × Patch P
  | .node a b _ =>
    if a.key u = none then
      w.up (a.depth + 1) a.resolve (calculate u b)
    else
      w.up (a.depth + 1) b.resolve (calculate u a)
  | _ => (w.pair 0, ⟨(w.pair 0).1, []⟩)

def reference (K : Keys P) (p : BeeKEM.Plan P) : Batch.Pair P × Patch P :=
  ((p.path.top, K.sk p.path.top), p.path)

def Valid (K : Keys P) : Prop := ∀ l, K.sk (w.pair l).1 = (w.pair l).2

theorem up_correct {K : Keys P} (ok : w.Valid K) (l : Nat) (peers : List P.PK)
    (p : BeeKEM.Plan P) :
    w.up l peers (reference K p) =
      reference K (p.extend K w.asTape l peers) := by
  simp only [up, reference, BeeKEM.Plan.extend, Patch.top, asTape, ok l, Version.wrap]

theorem correct {K : Keys P} (ok : w.Valid K) (u : U) (t : Tree U P) :
    w.calculate u t = reference K (t.plan K u w.asTape) := by
  induction t with
  | node a b vs left right =>
    rw [calculate, Tree.plan]
    split
    · rw [right, w.up_correct ok]
    · rw [left, w.up_correct ok]
  | _ =>
    simp only [calculate, Tree.plan, reference, Patch.top, asTape, ok 0, Prod.mk.eta]

end Material

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
