module

public import Proofs.BeeKEM.Security.SelectLevelsPaddingIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {Q : Nat} (le : q ≤ Q)

def reduceRow (tab : Table P m Q h) (j : Slot q) (r : Row P m Q h) : Row P m q h :=
  (r.1,fun l ↦ ((r.2 l).1 ∘ ordinal le m h,(r.2 l).2 ∘ route le j tab))

def project (x : Draw P m Q h) : Draw P m q h :=
  (x.1 ∘ embed le, fun i ↦ reduceRow le (table x) i (x.2 (Collect.slot le i)))

variable (hh : 0 < h) (x : Draw P m Q h) (i : Slot q)

theorem table_project : table (project le x) = shortTable le (table x) := rfl

theorem tags_project : Derived.tags (project le x) = Derived.tags x ∘ Collect.slot le := rfl

theorem key (l : Nat) :
    (tape hh (project le x) i).key l = (tape hh x (Collect.slot le i)).key l := by
  unfold tape
  dsimp only
  split <;> rfl

theorem dummy (l : Nat) :
    (tape hh (project le x) i).dummy l = (tape hh x (Collect.slot le i)).dummy l := by
  simp only [tape,dummyAt]
  split <;> rfl

theorem coins (l : Nat) {p : P.PK} (mem : p ∈ List.ofFn (prior i (table (project le x)))) :
    (tape hh (project le x) i).coins l p = (tape hh x (Collect.slot le i)).coins l p := by
  have eq (d : Fin h) : (((project le x).2 i).2 d).2 (recipient i (table (project le x)) p) =
      ((x.2 (Collect.slot le i)).2 d).2 (recipient (Collect.slot le i) (table x) p) := by
    exact congrArg ((x.2 (Collect.slot le i)).2 d).2 (route_recipient le i (table x) mem)
  simp only [tape]
  split <;> apply eq

theorem peers (u : User m) (t : Tree (User m) P) (l : Nat) :
    layerPeers t u (tape hh (project le x) i) l =
      layerPeers t u (tape hh x (Collect.slot le i)) l := by
  rw [layerPeers,layerPeers,dummy]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding
