module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRescueResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Recovery

open Attention (Law mass)
open ByRequest
open Share (Point weighted Thin)
open Finset
variable {W : Law m} {R : Nat → Nat} {d : Nat} {ε : Nat → ℝ≥0∞}

namespace Vary

variable {pq : PolyBound q} {U : Nat → Nat}

noncomputable def norm (v : Fin n → ℝ) := ∑ j, |v j|

theorem positive (v : Fin n → ℝ) : 0 ≤ norm v :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem pool {r : Nat} (v : Fin r → Fin n → ℝ)
    (each : ∀ i, ENNReal.ofReal |norm (v i)| ≤ δ) (f : Fin n → Fin r) :
    ENNReal.ofReal |norm (fun j ↦ v (f j) j)| ≤ (r : ℝ≥0∞) * δ := by
  have le : norm (fun j ↦ v (f j) j) ≤ ∑ i, norm (v i) := by
    unfold norm
    rw [Finset.sum_comm (s := (univ : Finset (Fin r))) (t := (univ : Finset (Fin n)))]
    exact sum_le_sum fun j _ ↦ single_le_sum (f := fun i ↦ |v i j|)
      (fun i _ ↦ abs_nonneg _) (mem_univ (f j))
  rw [abs_of_nonneg (positive _)]
  refine (ENNReal.ofReal_le_ofReal le).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ positive _)]
  refine (sum_le_sum (g := fun _ ↦ δ) (fun i _ ↦ ?_)).trans_eq ?_
  · simpa only [abs_of_nonneg (positive _)] using each i
  simp [nsmul_eq_mul]

theorem perturbs (v w : Fin n → ℝ) : |norm v - norm w| ≤ norm (fun j ↦ v j - w j) := by
  unfold norm
  rw [← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ ↦ abs_abs_sub_abs_le_abs_sub ..)

noncomputable def cells (g : Score m) (W : Law m) (pq : PolyBound q) (z k : Nat)
    (label : Transcript (User (m z)) → Fin n) (F : EndFilter.Test (User (m z))) (d : Fin n → Nat) :=
  fun j ↦ cell (g z k) label (kept W pq z k (d j) F) j

theorem Bounds.select {e : Nat}
    (low : ∀ d ≤ e, Bounds g W pq z k d c δ) {part : Partition (m z) (q z) n}
    (C : Classifier part) (i : Slot (q z)) (F : EndFilter.Test (User (m z)))
    (width : n ≤ c) (read : C.Within c) (cheap : Charged (q z) c F)
    (d : Fin n → Nat) (le : ∀ j, d j ≤ e) :
    ENNReal.ofReal |norm (fun j ↦ cell (g z k) (part i) (EndFilter.scored F k) j -
      cells g W pq z k (part i) F d j)| ≤ ((e+1 : Nat) : ℝ≥0∞) * δ := by
  let v := fun (a : Fin (e+1)) j ↦ cell (g z k) (part i) (EndFilter.scored F k) j -
    cell (g z k) (part i) (kept W pq z k a.val F) j
  exact pool v (fun a ↦ (low a.val (Nat.le_of_lt_succ a.isLt) C i F width read cheap).1)
    (fun j ↦ ⟨d j,Nat.lt_succ_of_le (le j)⟩)

end Vary

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
