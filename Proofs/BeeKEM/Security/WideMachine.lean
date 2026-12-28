module

public import Proofs.BeeKEM.Security.WideExtract

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def targets (tab : Table P m q h) (i : Slot q) (u : User m) (t : Tree (User m) P)
    (l : Fin h) : List P.PK :=
  Version.targets (tab (spare i l)) (siblingAt t u l.val).resolve

def packet (hh : 0 < h) (tab : Table P m q h) (s : Slot q)
    (vs : Fin h → Version P) (u : User m) (t : Tree (User m) P) : Patch P :=
  ⟨tab (focus s ⟨0, hh⟩), (List.ofFn fun l : Fin h ↦
    Batch.Pool.extract ((targets tab s u t l).map (recipient s tab)) (vs l)).reverse⟩

def machine (hh : 0 < h) (tab : Table P m q h) (rows : Slot q → Fin h → Version P) :
    Public.Inputs (User m) P where
  initial a := tab (init a)
  patch u op t :=
    let s := Repeated.slot q op
    packet hh tab s (rows s) u t
  compromise _ _ := []

def stage (hh : 0 < h) (fill : P.SK) (x : Draw P m q h) (start : Nat) :
    Public.Inputs (User m) P :=
  machine hh (table x) (bulk fill x start)

def render (hh : 0 < h) (fill : P.SK) (i : Slot q) (pool : Index m q h → P.PK)
    (side : Draw P m q h) (vs : Fin h → Version P) : Public.Inputs (User m) P :=
  let tab := rebuild i side pool vs
  machine hh tab fun s ↦ if s = i then vs else rest fill i tab side s

variable (hh : 0 < h) (K : Keys P) (fill : P.SK) (i : Slot q) (x : Sample P n m q h)
    (start cut : Nat)

theorem packet_eq (now : cut = if i.val < start then h else 0)
    (u : User m) (t : Tree (User m) P) :
    let tab := table (world K i x)
    packet hh tab i (given fill x cut) u t =
      packet hh tab i (bulk fill (world K i x) start i) u t := by
  intro tab
  simp only [packet]
  congr 3
  funext l
  exact extract_given K fill i x start cut now l _

theorem render_eq (when : i.val ≤ start ∧ start ≤ i.val + 1)
    (now : cut = if i.val < start then h else 0) :
    render hh fill i x.2 x.1.1.2.1.1 (given fill x cut) = stage hh fill (world K i x) start := by
  simp only [render, rebuild_eq K i x, stage, machine]
  congr 1
  funext u op t
  generalize Repeated.slot q op = s
  split
  · rename_i eq
    subst s
    exact packet_eq hh K fill i x start cut now u t
  · rename_i ne
    rw [rest_eq K fill i x ne start when]

end Proofs.BeeKEM.Security.Live.Wide
