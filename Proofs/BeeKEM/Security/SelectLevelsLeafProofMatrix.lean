module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofDual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

open Bands (Label Fixed threshold paths)
open Levels.Retention (Good)
open Replay.Nearby (Near)
variable {L : Label m q h r l} {w : Nat}

variable {f : Tokens m q l} {y z : Fin (l+1)}

abbrev Matrix (l : Nat) := Fin (l+1) → Fin (l+1) → Fin 2

def readRow (L : Label m q h r l) (t : Transcript (User m)) (y : Fin (l+1)) :
    Tick (Fin (l+1) → Fin 2) :=
  let src := read (pointer L.1 (L.2.2 y)) t
  let M := src.value.getD ⟨fun _ ↦ false,fun _ ↦ 0⟩
  let cells := Cost.Path.table (fun z : Fin (l+1) ↦
    (⟨if threshold L.1.val (L.2.2 z) ≤ level M (L.2.2 z) then 1 else 0,8⟩ : Tick (Fin 2)))
  ⟨cells.value,src.steps+cells.steps+(m+q+12)⟩

def matrix (L : Label m q h r l) (t : Transcript (User m)) : Tick (Matrix l) :=
  Cost.Path.table (readRow L t)

theorem matrix_iff (run : Replay.RealLog q hh k t) (L : Label m q h r l) (y z : Fin (l+1)) :
    (matrix L t).value y z = 1 ↔ Needs t L y z := by
  simp only [matrix,readRow,Cost.Path.table_value,read_value run,Option.getD_some,Needs,On,piece]
  split
  · next yes => exact iff_of_true rfl yes
  next no => exact iff_of_false (by decide) no

def matrixFee (m q h l : Nat) :=
  (l+1)*(fee m q h + ((l+1)*(8+3)+2) + (m+q+12) + 3) + 2

theorem matrix_steps (L : Label m q h r l) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (matrix L t).steps ≤ matrixFee m q h l := by
  apply Cost.Path.table_steps
  intro y
  exact Nat.add_le_add_right (Nat.add_le_add (read_steps _ len views)
    (Cost.Path.table_steps (p := 8) (fun _ ↦ le_rfl))) _

theorem matrix_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (l : Nat) : PolyBound (fun z ↦ matrixFee (m z) (q z) (h z) l) :=
  let a := ((poly pm pq ph).add (PolyBound.const ((l+1)*(8+3)+2))).add
    ((pm.add pq).add (PolyBound.const 12))
  ((PolyBound.const (l+1)).mul (a.add (PolyBound.const 3))).add (PolyBound.const 2)

abbrev DataSet (m q h r l : Nat) := Label m q h r l × Tokens m q l × Matrix l

def Records (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (b : DataSet m q h r l) :=
  ListExact hh k i t b.1 b.2.1 ∧ ∀ y z, b.2.2 y z = 1 ↔ Needs t b.1 y z

def collect (h r l k : Nat) (i : Slot q) (t : Transcript (User m)) :
    Tick (DataSet m q h r l) :=
  let b := Bands.read h r l k i t
  let c := reasons b.value i t
  let g := matrix b.value t
  ⟨(b.value,c.value,g.value),b.steps+c.steps+g.steps+4⟩

theorem records_collect (run : Replay.RealLog q hh k t) (pos : 0 < k) (len : t.log.length ≤ q+1)
    (hit : Screen.Accept k i.val t) (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (far : ¬ Near (paths (h := h) m q) k (r+l) i t) :
    Records hh k i t (collect h r l k i t).value :=
  ⟨reasons_exact run pos len hit full (Bands.read_fixed run hit full far),matrix_iff run _⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
