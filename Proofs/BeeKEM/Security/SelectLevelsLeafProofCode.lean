module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofMatrix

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

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def width (m q h r l : Nat) :=
  ((h+1)*(Bands.length m q r * Bands.length m q l)) *
    ((AncestorCheck.width m q)^(l+1) * (2^(l+1))^(l+1))

def labelCode (m q h r l : Nat) :
    Label m q h r l ≃ Fin ((h+1)*(Bands.length m q r * Bands.length m q l)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr
    (Bands.lineCode m q r) (Bands.lineCode m q l)).trans finProdFinEquiv)).trans finProdFinEquiv

def tokenCode (m q l : Nat) : Tokens m q l ≃ Fin ((AncestorCheck.width m q)^(l+1)) :=
  (Equiv.arrowCongr (Equiv.refl _) (AncestorCheck.encode _ _)).trans finFunctionFinEquiv

def matrixCode (l : Nat) : Matrix l ≃ Fin ((2^(l+1))^(l+1)) :=
  (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv).trans finFunctionFinEquiv

def encode (m q h r l : Nat) : DataSet m q h r l ≃ Fin (width m q h r l) :=
  (Equiv.prodCongr (labelCode m q h r l)
    ((Equiv.prodCongr (tokenCode m q l) (matrixCode l)).trans finProdFinEquiv)).trans finProdFinEquiv

theorem width_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (r l : Nat) :
    PolyBound (fun z ↦ width (m z) (q z) (h z) r l) :=
  let one := PolyBound.const 1
  let arr := (pm.add one).add (pq.add one)
  let left := (ph.add one).mul ((pow_poly arr (r+1)).mul (pow_poly arr (l+1)))
  left.mul ((pow_poly (AncestorCheck.width_poly pm pq) (l+1)).mul
    (PolyBound.const ((2^(l+1))^(l+1))))

def total (m q h r l : Nat) := Bands.fee m q h r l +
  ((l+1)*(firstFee m q h+3)+2) + matrixFee m q h l + 4

theorem collect_steps (h r l k : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) :
    (collect h r l k i t).steps ≤ total m q h r l :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Bands.read_steps h r l k i len views)
    (reasons_steps _ i len views)) (matrix_steps _ len views)) _

theorem total_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (r l : Nat) :
    PolyBound (fun z ↦ total (m z) (q z) (h z) r l) :=
  let arr := ((PolyBound.const (l+1)).mul ((first_poly pm pq ph).add (PolyBound.const 3))).add
    (PolyBound.const 2)
  (((Bands.poly pm pq ph r l).add arr).add (matrix_poly pm pq ph l)).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
