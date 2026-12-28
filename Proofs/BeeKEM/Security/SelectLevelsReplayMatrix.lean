module

public import Proofs.BeeKEM.Security.SelectLevelsReplayShadow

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

def oneModel (same : HeaderLog.Equality m q h) (data : Tables m) : Tick (Fin L → Bool) :=
  let ms := book (HeaderLog.label same) t.dag t.log
  let results := Cost.Path.table fun j ↦ inspect hh k (F j) same ms.value data
  ⟨results.value,ms.steps + results.steps + 2⟩

def matrix (data : Tables m) : Tick (Fin W → Fin L → Bool) :=
  Cost.Path.table fun b ↦ oneModel hh k F t (models b) data

theorem matrix_iff (b : Fin W) (j : Fin L) :
    (matrix hh k F models t (records t.log)).value b j = true ↔
      (F j).Admitted hh k t (models b) := by
  simp only [matrix,table_value,oneModel,book_value,inspect_iff]

def lineFee (q N L : Nat) := bookFee q + (L*(inspectFee q N+3)+2) + 2
def matrixFee (q N L W : Nat) := W*(lineFee q N L+3)+2

theorem line_steps (same : HeaderLog.Equality m q h) (len : t.log.length ≤ q+1)
    (small : (anchor t.log).value ≤ q+1) {data : Tables m} (fit : Meter.Log.Fits data (q+1)) :
    (oneModel hh k F t same data).steps ≤ lineFee q (count m q h) L := by
  unfold oneModel lineFee
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add (book_steps _ _ _ len small)
  apply table_steps
  intro j
  rw [book_value]
  exact inspect_steps hh k (F j) t same fit

theorem matrix_steps (len : t.log.length ≤ q+1) (small : (anchor t.log).value ≤ q+1)
    {data : Tables m} (fit : Meter.Log.Fits data (q+1)) :
    (matrix hh k F models t data).steps ≤ matrixFee q (count m q h) L W :=
  table_steps (fun b ↦ line_steps hh k F t (models b) len small fit)

theorem matrix_poly {q N L W : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N)
    (pl : PolyBound L) (pw : PolyBound W) :
    PolyBound (fun z ↦ matrixFee (q z) (N z) (L z) (W z)) :=
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let tests := (pl.mul ((inspect_poly pq pn).add three)).add two
  let row := ((book_poly pq).add tests).add two
  (pw.mul (row.add three)).add two

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
