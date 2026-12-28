module

public import Proofs.BeeKEM.Security.VaryMain
public import Proofs.BeeKEM.Security.ScreenScore
public import Proofs.BeeKEM.Security.GeneralCutLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Varying

abbrev Tail {q : Nat} (i : Slot q) := Fin (q - i.val)

def index (i : Slot q) (j : Tail i) : Slot q := ⟨i.val+1+j.val, by have := j.isLt; omega⟩

theorem later (i : Slot q) (j : Tail i) : i < index i j := by
  rw [Fin.lt_def, index]
  dsimp only
  omega

theorem reaches {i j : Slot q} (h : i < j) : ∃ a : Tail i, index i a = j := by
  have := j.isLt
  rw [Fin.lt_def] at h
  refine ⟨⟨j.val - (i.val + 1), by omega⟩, Fin.ext ?_⟩
  simp only [index]
  omega

abbrev Book (P : Suite) {q : Nat} (i : Slot q) := Tail i → Batch.Pair P

def book (hh : 0 < h) (i : Slot q) (x : Draw P m q h) : Book P i :=
  fun j ↦ x.1 (focus (index i j) ⟨0, hh⟩)

def names {i : Slot q} (b : Book P i) := fun j ↦ (b j).1

def known {i : Slot q} (b : Book P i) (p : P.PK) : Bool :=
  decide (p ∈ List.ofFn (names b))

def lookup (fill : P.SK) {i : Slot q} (b : Book P i) (p : P.PK) : P.SK :=
  Batch.Pool.byKey (names b) (fun j ↦ (b j).2) fill p

def expose (fill : P.SK) {i : Slot q} (b : Book P i) (I : Public.Inputs (User m) P) :
    Public.Inputs (User m) P :=
  { I with compromise := fun _ ps ↦ ps.map fun p ↦ (p, lookup fill b p) }

theorem lists (fill : P.SK) {i : Slot q} (b : Book P i) (I : Public.Inputs (User m) P) :
    Screen.Lists (expose fill b I) := by
  intro u ps
  simp [expose, Function.comp_def]

variable (hh : 0 < h) (fill : P.SK) (i : Slot q) {x : Draw P m q h} {K : Keys P}

theorem recognizes {p : P.PK} (src : ∃ j : Slot q, i < j ∧ table x (focus j ⟨0, hh⟩) = p) :
    known (book hh i x) p = true := by
  obtain ⟨j, lt, rfl⟩ := src
  obtain ⟨a, rfl⟩ := reaches lt
  exact decide_eq_true (List.mem_ofFn.mpr ⟨a, rfl⟩)

theorem lookup_eq (v : Valid K x) {p : P.PK} (mem : known (book hh i x) p = true) :
    lookup fill (book hh i x) p = K.sk p := by
  let b := book hh i x
  have hp : p ∈ List.ofFn (names b) := of_decide_eq_true mem
  let j := Batch.Pool.first (names b) p hp
  rw [lookup, Batch.Pool.byKey_mem _ _ hp]
  exact (v.1 (focus (index i j) ⟨0,hh⟩)).symm.trans
    (congrArg K.sk (Batch.Pool.first_eq (names b) _ hp))

theorem agrees (v : Valid K x) (e : P.SK ↪ Bits n) (J : Public.Inputs (User m) P) :
    ((generate m q h hh K e).publicInputs x).Agrees (expose fill (book hh i x) J)
      (fun _ p ↦ known (book hh i x) p = true) := by
  intro u ps ok
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p) (lookup_eq hh fill i v (ok p hp)).symm

theorem book_eq (K : Keys P) {j : Slot q} (le : j ≤ i) (z : Sample P n m q h) :
    book hh i (world K j z) = book hh i z.1.1.2.1.1 :=
  funext fun a ↦ name_later K j z (le.trans_lt (later i a)) ⟨0, hh⟩

end Proofs.BeeKEM.Security.Live.Wide.Later
