module

public import Proofs.BeeKEM.Security.CommonAdaptiveChain
public import Proofs.BeeKEM.Security.CommonPrefixMaterial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Decision

abbrev Entry (P : Suite) := P.PK × Option P.SK

structure Stock (P : Suite) (m q h : Nat) where
  start : User m → Entry P
  dummy : Slot q → Fin h → P.PK
  earlier : Slot q → Option (Epoch P m q h)

variable (mark : User m → Bool) (d : Nat)

def first (u : User m) : Decision P m q h (Entry P) :=
  if mark u then .ask (.registered u) fun p ↦ .done (p, none)
  else .ask (.localKey u) fun z ↦ .done (z.1, some z.2)

def before (j : Slot q) : Decision P m q h (Option (Epoch P m q h)) :=
  if j.val < d then .ask (.epoch j) fun a ↦ .done (some a)
  else .done none

def extra (j : Slot q) : Decision P m q h (Fin h → P.PK) :=
  .ask (.dummy j) fun v ↦ .done v

def collect : Decision P m q h (Stock P m q h) :=
  (gather (first mark)).chain fun users ↦
    (gather extra).chain fun dummy ↦
      (gather (before d)).chain fun epochs ↦ .done ⟨users, dummy, epochs⟩

def real (x : Draw P m q h) : Stock P m q h where
  start u := (table x (init u), if mark u then none else some (x.1 (init u)).2)
  dummy i l := table x (spare i l)
  earlier i := if i.val < d then some (readEpoch x i) else none

theorem collect_value (x : Draw P m q h) :
    (collect mark d).value (tape x) = real mark d x := by
  have user (u : User m) :
      (first mark u).value (tape x) = (real mark d x).start u := by
    cases eq : mark u <;> simp [first, eq, real, value, eval, tape, table]
  have row (i : Slot q) :
      (before d i).value (tape x) = (real mark d x).earlier i := by
    by_cases eq : i.val < d <;> simp [before, eq, real, value, eval, tape]
  simp only [collect, value_chain, value_gather, user, row]
  rfl

def Fits (N : Mask m q) : Prop :=
  N.initial = mark ∧ ∀ i, i.val < d → N.row i = false

theorem collect_permitted (N : Mask m q) (w : Inputs P m q h) :
    permitted N (collect mark d) w ↔ Fits mark d N := by
  have user (u : User m) :
      permitted N (first mark u) w ↔ N.initial u = mark u := by
    cases eq : mark u <;> simp [first, eq, permitted, eval, Field.allowed]
  have row (i : Slot q) :
      permitted N (before d i) w ↔ (i.val < d → N.row i = false) := by
    by_cases eq : i.val < d <;> simp [before, eq, permitted, eval, Field.allowed]
  have dummy (i : Slot q) : permitted N (extra i) w := by
    simp [extra, permitted, eval, Field.allowed]
  simp only [collect, permitted_chain, permitted_gather, user, row, dummy, implies_true, true_and]
  simp [permitted, eval, Fits, funext_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
