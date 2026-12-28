module

public import Proofs.BeeKEM.Security.SelectLevelsReplayMatrix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)
open Cost (ViewBound)
open Cost.Path (table_steps table_value)
open Select.Meter.Log (Tables records testAll testAll_steps testAll_value testBound test_poly
  extract extract_value extractBound extract_steps extract_poly)
open Select.Meter (first_steps first_value Classifier)

variable {L W : Nat} (hh : 0 < h) (k : Nat)
    (F : Fin L → Profile m q) (models : Fin W → HeaderLog.Equality m q h)
    (t : Transcript (User m))

def passes (R : Fin W → Fin L → Bool) (j : Fin L) : Tick Bool :=
  testAll W (fun b ↦ ⟨R b j,2⟩)

def findIndex (R : Fin W → Fin L → Bool) : Tick (Option (Fin L)) :=
  let found := Select.Meter.first (passes R) (List.finRange L)
  ⟨found.value,found.steps + 4*L + 2⟩

def search : Tick (Option (Fin L)) :=
  let start := anchor t.log
  if start.value ≤ q+1 then
    let data := extract t.log
    let a := matrix hh k F models t data.value
    let out := findIndex a.value
    ⟨out.value,start.steps + 3 + (data.steps + a.steps + out.steps + 3)⟩
  else ⟨none,start.steps + 3⟩

def Usable (j : Fin L) : Prop := ∀ b, (F j).Admitted hh k t (models b)

theorem search_value (ok : (anchor t.log).value ≤ q+1) :
    (search hh k F models t).value = (List.finRange L).find?
      (fun j ↦ (passes (matrix hh k F models t (records t.log)).value j).value) := by
  simp only [search,ok,ite_true,extract_value,findIndex,first_value]

theorem passes_iff (j : Fin L) :
    (passes (matrix hh k F models t (records t.log)).value j).value = true ↔
      Usable hh k F models t j := by
  simp only [passes,testAll_value,List.all_eq_true,List.mem_finRange,true_implies,matrix_iff,Usable]

theorem selected (fallback : Fin L) (ok : (anchor t.log).value ≤ q+1) :
    Usable hh k F models t ((search hh k F models t).value.getD fallback) ↔
      ∃ j, Usable hh k F models t j := by
  refine ⟨fun a ↦ ⟨_,a⟩,?_⟩
  rintro ⟨j,works⟩
  rw [search_value hh k F models t ok]
  generalize eq : (List.finRange L).find? _ = result
  cases result with
  | some a =>
    have found := List.find?_some eq
    exact (passes_iff hh k F models t a).mp found
  | none =>
    have no := List.find?_eq_none.mp eq j (List.mem_finRange j)
    exact (no ((passes_iff hh k F models t j).mpr works)).elim

def indexFee (L W : Nat) := scanBound L (testBound W 2) + 4*L + 2

theorem index_steps (R : Fin W → Fin L → Bool) : (findIndex R).steps ≤ indexFee L W := by
  unfold findIndex indexFee
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add_right _ (4*L)
  apply first_steps List.length_finRange.le
  intro j _
  exact testAll_steps fun _ ↦ le_rfl

def searchFee (q N L W : Nat) := Lottery.Audit.readBound (q+1) + 3 +
  (extractBound (q+1) + matrixFee q N L W + indexFee L W + 3)

theorem search_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (search hh k F models t).steps ≤ searchFee q (count m q h) L W := by
  have start := Nat.add_le_add_right (anchor_steps t.log len) 3
  unfold search searchFee
  dsimp only
  split
  next small =>
    have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
      rw [extract_value]
      exact Meter.Log.fits len views
    exact Nat.add_le_add start (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (extract_steps len) (matrix_steps hh k F models t len small fit))
      (index_steps _)) _)
  exact start.trans (Nat.le_add_right _ _)

theorem search_poly {q N L W : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N)
    (pl : PolyBound L) (pw : PolyBound W) :
    PolyBound (fun z ↦ searchFee (q z) (N z) (L z) (W z)) :=
  let u := pq.add (PolyBound.const 1)
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let pick := ((scan_poly pl (test_poly pw two)).add ((PolyBound.const 4).mul pl)).add two
  ((Lottery.Audit.read_poly u).add three).add
    ((((extract_poly u).add (matrix_poly pq pn pl pw)).add pick).add three)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
