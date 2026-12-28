module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocalGroupResult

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

def entry (B : Menu M Q c) (a : Fin B.size) : Reach.Entry M Q :=
  ⟨B.entry a,B.read a⟩

def rescues (u : Point (m z) (q z) → Prop) (B : Menu (m z) (q z) c)
    (k : Nat) (x : Point (m z) (q z)) :=
  u x ∧ ∃ a, Share.pays z k (entry B a) x

theorem transfer (W : Law m) (q : Nat → Nat) (z k : Nat) (u : Point (m z) (q z) → Prop) :
    (W z k).value (fun t ↦ ∃ p, u (p,t)) ≤ (q z+1 : Nat) * (weighted W q z k).value u := by
  let f := fun p : Slot (q z) ↦ (W z k).value fun t ↦ u (p,t)
  change _ ≤ (↑(q z+1) : ℝ≥0∞) * ((∑ p, f p) / ↑(q z+1))
  rw [ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top _)]
  simpa only [f,mem_univ,true_and] using (W z k).exists_le (fun p t ↦ u (p,t)) univ

variable {u : Point (m z) (q z) → Prop}

theorem capped (few : Thin W q d z k u) (B : Menu (m z) (q z) c)
    (read : c ≤ Reach.budget q d z) :
    (z : ℝ≥0∞)^d * (weighted W q z k).value (rescues u B k) ≤ B.size := by
  let f := fun a x ↦ u x ∧ Share.pays z k (entry B a) x
  have le : (weighted W q z k).value (rescues u B k) ≤
      ∑ a, (weighted W q z k).value (f a) := by
    refine ((weighted W q z k).mono ?_).trans ((weighted W q z k).exists_le f univ)
    exact fun x ⟨yes,a,caught⟩ ↦ ⟨a,mem_univ _,yes,caught⟩
  refine (mul_le_mul_right le _).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _a : Fin B.size, (1 : ℝ≥0∞) := sum_le_sum fun a _ ↦
      few ⟨entry B a,fun t len views ↦ (B.fee a t len views).trans read⟩
    _ = _ := by simp

theorem per_request (few : Thin W q (d+d) z k u) (B : Menu (m z) (q z) (z^d)) :
    (z : ℝ≥0∞)^d * (weighted W q z k).value (rescues u B k) ≤ 1 := by
  by_cases zero : (z : ℝ≥0∞)^d = 0
  · rw [zero,zero_mul]
    exact zero_le
  have p : 1 ≤ z^d := Nat.one_le_iff_ne_zero.mpr (fun bad ↦ zero (by exact_mod_cast bad))
  have le : z^d ≤ Reach.budget q (d+d) z := by
    rw [Reach.budget,pow_add]
    exact (Nat.le_mul_of_pos_right _ p).trans (Nat.le_add_left ..)
  apply (ENNReal.mul_le_mul_iff_right zero (by finiteness)).mp
  rw [← mul_assoc,← pow_add,mul_one]
  exact (capped few B le).trans (by exact_mod_cast B.bound)

theorem per_record (few : Thin W q (d+d) z k u) (B : Menu (m z) (q z) (z^d)) :
    (z : ℝ≥0∞)^d * (W z k).value (fun t ↦ ∃ p, rescues u B k (p,t)) ≤ (q z+1 : Nat) := by
  refine (mul_le_mul_right (transfer W q z k _) _).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_right (per_request few B) _).trans_eq (mul_one _)

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
