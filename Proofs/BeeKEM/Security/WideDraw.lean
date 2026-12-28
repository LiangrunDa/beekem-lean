module

public import Proofs.BeeKEM.Security.WideAddress
public import Proofs.BeeKEM.Security.RepeatedSources

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Names (P : Suite) (m q h : Nat) := Address m q h → Batch.Pair P
abbrev Extras (P : Suite) (m q h : Nat) := Fin h → Batch.Pool.Extra P (count m q h)
abbrev Row (P : Suite) (m q h : Nat) := Batch.Root.Origin P × Extras P m q h
abbrev Rows (P : Suite) (m q h : Nat) := Slot q → Row P m q h
abbrev Draw (P : Suite) (m q h : Nat) := Names P m q h × Rows P m q h
abbrev Side (P : Suite) (n m q h : Nat) :=
  (Draw P m q h × Position.Prefix (Bits n) (q+1)) × Bits n

def table (x : Draw P m q h) : Table P m q h := fun a ↦ (x.1 a).1

def root (x : Draw P m q h) (i : Slot q) : Batch.Pair P := (x.2 i).1.2

def dummyAt (tab : Table P m q h) (i : Slot q) (l : Nat) : P.PK :=
  if hl : l < h then tab (spare i ⟨l, hl⟩) else tab (init 0)

def tape (hh : 0 < h) (x : Draw P m q h) (i : Slot q) : Tape P where
  key l := if hl : l < h then table x (focus i ⟨l, hl⟩) else (root x i).1
  dummy l := dummyAt (table x) i (l-1)
  coins l p := if hl : l-1 < h then ((x.2 i).2 ⟨l-1, hl⟩).2 (recipient i (table x) p)
    else ((x.2 i).2 ⟨0, hh⟩).2 (recipient i (table x) p)

def generate (m q h : Nat) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) : Data (User m) (Draw P m q h) P n where
  anchor := 0
  keys _ := K
  initial x a := table x (init a)
  tape x _ op := tape hh x (Repeated.slot q op)
  encode := e

def Valid (K : Keys P) (x : Draw P m q h) : Prop :=
  (∀ j, K.sk (x.1 j).1 = (x.1 j).2) ∧ ∀ i, K.sk (root x i).1 = (root x i).2

end Proofs.BeeKEM.Security.Live.Wide
