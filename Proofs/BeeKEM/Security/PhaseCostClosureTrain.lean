module

public import Proofs.BeeKEM.Security.PhaseCostClosureTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)

open Teach.Meter (Code Codes Fast compareCost)
open Pack (Labeling Feature)
open Pack.Labeling (Cells Cache sameLog)
open Cost (someOf someOf_steps scanBound scan_poly)
open Select.Meter.Log (some_value)

variable {m q B W t : Nat} {S : Labeling (Fin t) m q B} (R : Store m q B W t)

def start (prev : Cells t q) (i : Fin B) (u : User m) : Tick Bool :=
  testSome t fun a ↦
    let r := R a
    let hit := testSome (q+1) fun j ↦ ⟨prev[a.val][j.val] && r.initial j u,7⟩
    ⟨decide (r.group = i) && hit.value,hit.steps+Nat.clog 2 B+6⟩

theorem start_value (ok : Represents R S) (prev : Cells t q) (i : Fin B) (u : User m) :
    (start R prev i u).value = S.starts prev i u := by
  simp only [start,testSome_value,ok.group,ok.initial,Labeling.starts]

def startPrice (q t B : Nat) := testBound t (testBound (q+1) 7+Nat.clog 2 B+6)

theorem start_steps (prev : Cells t q) (i : Fin B) (u : User m) :
    (start R prev i u).steps ≤ startPrice q t B := by
  apply testSome_steps
  intro a
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add_right _ (Nat.clog 2 B)
  apply testSome_steps
  intro j
  exact le_rfl

def words (prev : Cells t q) (s : Wide.Slot q) (i : Fin B) :
    Tick (List (List (Query (User m)))) :=
  let saved := (List.finRange t).filter fun a ↦ decide ((R a).group = i) && prev[a.val][s.val]
  ⟨saved.map fun a ↦ Feature.key m ((R a).word s),
    t*(Nat.clog 2 B+14) + saved.length*(Nat.clog 2 W+8) + 3⟩

theorem words_value (ok : Represents R S) (prev : Cells t q) (s : Wide.Slot q) (i : Fin B) :
    (words R prev s i).value = S.words prev s i := by
  simp only [words,ok.group,ok.view,Labeling.words]

def wordsPrice (t B W : Nat) := t*(Nat.clog 2 B+14) + t*(Nat.clog 2 W+8) + 3

theorem words_steps (prev : Cells t q) (s : Wide.Slot q) (i : Fin B) :
    (words R prev s i).steps ≤ wordsPrice t B W := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  exact (List.length_filter_le ..).trans List.length_finRange.le

def compile : Tick (Cache m q B) :=
  let done := rounds R (q+1)
  let initial := grid (start R done.value)
  let rows := grid (words R done.value)
  ⟨⟨initial.value,rows.value⟩,done.steps+initial.steps+rows.steps+4⟩

theorem compile_value (ok : Represents R S) : (compile R).value = S.train := by
  simp only [compile,rounds_value R ok,grid_value,start_value R ok,words_value R ok,
    Labeling.train]

def price (m q t B W : Nat) :=
  roundPrice q t B W (q+1) + gridPrice B (m+1) (startPrice q t B)
    + gridPrice (q+1) B (wordsPrice t B W) + 4

theorem compile_steps : (compile R).steps ≤ price m q t B W :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (rounds_steps R _)
    (grid_steps (start_steps R _))) (grid_steps (words_steps R _))) 4

theorem price_poly {m q t B W : Nat → Nat} (pm : PolyBound m)
    (pq : PolyBound q) (pt : PolyBound t) (pB : PolyBound B) (pW : Short W) :
    PolyBound (fun z ↦ price (m z) (q z) (t z) (B z) (W z)) :=
  let one := PolyBound.const 1
  let rows := pq.add one
  let bits : Short B := pB.clog_two
  let people := test_poly pt (((test_poly rows (PolyBound.const 7)).add bits).add (PolyBound.const 6))
  let terms := ((pt.mul (PolyBound.add bits (PolyBound.const 14))).add
    (pt.mul (PolyBound.add pW (PolyBound.const 8)))).add (PolyBound.const 3)
  (((rounds_poly pq pt bits pW rows).add (grid_poly pB (pm.add one) people)).add
    (grid_poly rows pB terms)).add (PolyBound.const 4)

def lookup (D : Cache m q B) (i : Fin B) (s : Wide.Slot q) (w : Fin W) : Tick Bool :=
  let r := someOf D.words[s.val][i.val] fun ys ↦ ⟨sameLog (Feature.key m w) ys,Nat.clog 2 W+8⟩
  ⟨r.value,r.steps+6⟩

theorem lookup_value (D : Cache m q B) (i : Fin B) (s : Wide.Slot q) (w : Fin W) :
    (lookup D i s w).value = D.online.read i s (Feature.key m w) := by
  simp only [lookup,some_value,Cache.online]

def readPrice (t W : Nat) := scanBound t (Nat.clog 2 W+8)+6

theorem lookup_steps (S : Labeling (Fin t) m q B) (i : Fin B) (s : Wide.Slot q) (w : Fin W) :
    (lookup S.train i s w).steps ≤ readPrice t W := by
  apply Nat.add_le_add_right _ 6
  apply someOf_steps (S.words_le s i)
  exact fun _ _ ↦ le_rfl

theorem read_poly {t W : Nat → Nat} (pt : PolyBound t) (pW : Short W) :
    PolyBound (fun z ↦ readPrice (t z) (W z)) :=
  (scan_poly pt (PolyBound.add pW (PolyBound.const 8))).add (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter
