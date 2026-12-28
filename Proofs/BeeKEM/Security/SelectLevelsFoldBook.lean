module

public import Proofs.BeeKEM.Security.SelectLevelsFoldClear

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

def firstCost (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (initial hh i t) (blocked k t)

def rowCost (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (old hh i t) (held k i t)

def price (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  firstCost hh k i t * rowCost hh k i t

theorem first_pos : 0 < firstCost hh k i t := Nat.choose_pos (Nat.le_add_right _ _)

theorem row_pos : 0 < rowCost hh k i t := Nat.choose_pos (Nat.le_add_right _ _)

theorem first_le : firstCost hh k i t ≤ price hh k i t := Nat.le_mul_of_pos_right _ row_pos

theorem row_le : rowCost hh k i t ≤ price hh k i t := Nat.le_mul_of_pos_left _ first_pos

theorem separates {X Y : Finset (User m)} (free : Disjoint X Y) (cost : Separator.fee X Y ≤ L) :
    ∃ a, X ⊆ FilterBook.book m L a ∧ Disjoint (FilterBook.book m L a) Y := by
  obtain ⟨A,mem,sub,sep⟩ := Separator.all m L X Y free cost
  obtain ⟨a,rfl⟩ := FilterBook.in_book mem
  exact ⟨a,sub,sep⟩

noncomputable def count (m q L R : Nat) := FilterBook.count m L * FilterBook.count q R

noncomputable def book (i : Slot q) (L R : Nat) (a : Fin (count m q L R)) : Mask m q :=
  let b : Fin (FilterBook.count m L) × Fin (FilterBook.count q R) := finProdFinEquiv.symm a
  mask i (FilterBook.book m L b.1) (FilterBook.book q R b.2)

theorem count_poly {m q L R : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pr : PolyBound R) :
    PolyBound (fun z ↦ count (m z) (q z) (L z) (R z)) :=
  (FilterBook.count_poly pm pl).mul (FilterBook.count_poly pq pr)

theorem affordable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Full hh k i t) (left : firstCost hh k i t ≤ L) (right : rowCost hh k i t ≤ R) :
    ∃ a, Covers (book i L R a) hh k i t := by
  obtain ⟨a,x,clear⟩ := separates full.initial_clear left
  obtain ⟨b,y,away⟩ := separates full.row_clear right
  refine ⟨finProdFinEquiv (a,b),?_⟩
  simp only [book,Equiv.symm_apply_apply]
  exact (covered_iff run hit).mpr ⟨full,x,clear,y,away⟩

theorem of_price (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Full hh k i t) (cheap : price hh k i t ≤ L) :
    ∃ a, Covers (book i L L a) hh k i t :=
  affordable run hit full (first_le.trans cheap) (row_le.trans cheap)

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
