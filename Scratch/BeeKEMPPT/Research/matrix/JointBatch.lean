import Scratch.BeeKEMPPT.Research.matrix.JointValidation
import Scratch.BeeKEMPPT.Research.matrix.ScalarGrid

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Batch
open IdealSecret PPT PPT.Frontier Finset Record
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Rectangle (order sign)
open Rectangle.Grid (UniformAt atIndex)
open scoped BigOperators
set_option synthInstance.maxSize 2048

structure Common (P : Suite) (n d : ℕ) where
  tape : Bits d
  root : P.PK
  tag : Fin n → P.PK
  cand : Fin n → P.DK × P.DK
  dir : Fin n → Bool

abbrev Data (P : Suite) (n d : ℕ) := Common P n d × (P.PK × P.SK) × P.PK × P.CT
abbrev Columns (n l b : ℕ) := Fin n → Bits l × Bits b × Bool
abbrev Draw (n d b l c : ℕ) :=
  Bits d × Bits l × Bits l × Bits l × Columns n l b × Bits c
abbrev Point (d b l c : ℕ) :=
  Bits d × Bits l × Bits l × Bits l × (Bits l × Bits b × Bool) × Bits c

variable {P : Suite} {n d b l c : ℕ} (e : P.DK ≃ Bits b)
    (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins)
    (obs : Bits d → Observe P)

def actual (x : Draw n d b l c) : Data P n d :=
  let old := pair x.2.1
  let f := pair x.2.2.1
  let M := pair x.2.2.2.1
  let ys := x.2.2.2.2.1
  let tag := fun i ↦ (pair (ys i).1).1
  let cand := fun i ↦ order (ys i).2.2 (P.share (tag i) M.2) (e.symm (ys i).2.1)
  let C := P.enc (P.share old.1 f.2) M.2 (coin x.2.2.2.2.2)
  (⟨x.1,M.1,tag,cand,fun i ↦ (ys i).2.2⟩,old,f.1,C)

def signed (data : Data P n d) (i : Fin n) : ℝ :=
  let D := data.1
  let read := obs D.tape data.2.1 data.2.2.1 D.root (D.tag i) data.2.2.2
  sign (D.dir i) * (read (D.cand i).1 - read (D.cand i).2)

def score (data : Data P n d) := 𝔼 i, signed obs data i

def extract (i : Fin n) : Draw n d b l c → Point d b l c :=
  Prod.map id (Prod.map id (Prod.map id (Prod.map id (Prod.map (fun ys ↦ ys i) id))))

theorem identity (X : Type) [Fintype X] : UniformAt (@id X) := fun _ ↦ rfl

theorem extract_law (i : Fin n) :
    UniformAt (extract (d := d) (b := b) (l := l) (c := c) i) := by
  unfold extract
  exact (identity _).prod ((identity _).prod ((identity _).prod ((identity _).prod
      ((UniformAt.prod (atIndex _ i) (identity _))))))

theorem swap {X : Type} (f : X → ℝ) (s : Bool) (x y : X) :
    sign s * (f (order s x y).1 - f (order s x y).2) = f x - f y := by
  cases s <;> simp [sign,order]

def atPoint (x : Point d b l c) :=
  let old := pair x.2.1
  let f := pair x.2.2.1
  let M := pair x.2.2.2.1
  let y := x.2.2.2.2.1
  let tag := (pair y.1).1
  let v := order y.2.2 (P.share tag M.2) (e.symm y.2.1)
  let C := P.enc (P.share old.1 f.2) M.2 (coin x.2.2.2.2.2)
  let read := obs x.1 old f.1 M.1 tag C
  sign y.2.2 * (read v.1 - read v.2)

theorem column_law (i : Fin n) :
    (𝔼 x : Draw n d b l c, signed obs (actual e pair coin x) i) =
      𝔼 ω, oneMean e pair coin (obs ω) := by
  refine (extract_law i (atPoint e pair coin obs)).trans ?_
  simp only [Point, uniform_product, atPoint, swap, Fintype.expect_const, oneMean, trial,
    expect_sub_distrib]
  refine congrArg₂ (· - ·) rfl ?_
  refine expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ ?_
  refine expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ ?_
  exact expect_comm _ _ _

theorem score_law (n : ℕ) [NeZero n] :
    (𝔼 x : Draw n d b l c, score obs (actual e pair coin x)) =
      𝔼 ω, oneMean e pair coin (obs ω) := by
  rw [show (𝔼 x : Draw n d b l c, score obs (actual e pair coin x)) =
      𝔼 i, 𝔼 x : Draw n d b l c, signed obs (actual e pair coin x) i from expect_comm _ _ _]
  simp only [column_law, Fintype.expect_const]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Batch
