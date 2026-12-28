module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeLight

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Isolated

open Attention (Law)
open Finset
variable {W : Law m} {u : Test m q} {E : Library m q}

def near (b : Nat) (z k : Nat) (i : Slot (q z)) (B : Storage.Table (m z) (q z))
    (t : Transcript (User (m z))) := (defects B k i t).card ≤ b

def far (D : Library m q) (b : Nat) : Test m q :=
  fun z k i t ↦ ∀ j, ¬ near (m := m) (q := q) b z k i (D.entry z j) t

def joint (D : Library m q) (b : Nat) (z k : Nat)
    (B : ∀ _ : Slot (q z), Storage.Table (m z) (q z)) (t : Transcript (User (m z))) :=
  ∃ i : Slot (q z), Screen.Accept k i.val t ∧ far D b z k i t ∧ near (m := m) (q := q) b z k i (B i) t

theorem sum_le {X : Type} {n : Nat} (μ : Concentration.Weights X) (lo : 0 < n)
    (f : Fin n → X → Prop) (c : ℝ≥0∞)
    (ok : ∀ i, (n : ℝ≥0∞) * c * μ.value (f i) ≤ 1) :
    c * μ.value (fun t ↦ ∃ i, f i t) ≤ 1 := by
  have h := μ.exists_le f univ
  simp only [mem_univ,true_and] at h
  apply (ENNReal.mul_le_mul_iff_right (a := (n : ℝ≥0∞))
    (by exact_mod_cast lo.ne') (ENNReal.natCast_ne_top _)).mp
  rw [mul_one,← mul_assoc]
  apply le_trans (mul_le_mul_right h _)
  rw [Finset.mul_sum]
  refine (sum_le_sum fun i _ ↦ ok i).trans_eq ?_
  simp

theorem greedy (W : Law m) (pq : PolyBound q) (b : Nat) :
    ∃ D : Library m q, ∀ z k, k ≤ q z+2 → ∀ B, (z : ℝ≥0∞)^b * (W z k).value (joint D b z k B) ≤ 1 := by
  let n z := (q z+1)*z^b
  let w z := 2*n z+1
  have pw : PolyBound w :=
    ((PolyBound.const 2).mul ((pq.add (PolyBound.const 1)).mul (Limit.power b))).add (PolyBound.const 1)
  choose A ok using fun z k (i : Slot (q z)) ↦
    (W z k).exhaust (Screen.Accept k i.val) (near (m := m) (q := q) b z k i) (n z)
  let D : Library m q := {
    size := fun z ↦ (q z+3)*((q z+1)*w z)
    poly := (pq.add (PolyBound.const 3)).mul ((pq.add (PolyBound.const 1)).mul pw)
    entry := fun z a ↦
      let j : Fin (q z+3) × Fin ((q z+1)*w z) := finProdFinEquiv.symm a
      let l : Slot (q z) × Fin (w z) := finProdFinEquiv.symm j.2
      A z j.1.val l.1 l.2 }
  refine ⟨D,fun z k cap B ↦ ?_⟩
  unfold joint
  apply sum_le _ (Nat.succ_pos (q z))
  intro i
  have best := ok z k i (B i)
  rw [show (n z : ℝ≥0∞) = ((q z+1 : Nat) : ℝ≥0∞) * (z : ℝ≥0∞)^b by
    simp only [n,Nat.cast_mul,Nat.cast_pow]] at best
  refine le_trans ?_ best
  refine mul_le_mul_right ((W z k).mono ?_) _
  rintro t ⟨hit,miss,close⟩
  refine ⟨⟨hit,fun j ↦ ?_⟩,close⟩
  let v : Fin (q z+3) := ⟨k,Nat.lt_succ_of_le cap⟩
  simpa only [D,Equiv.symm_apply_apply,v] using
    miss (finProdFinEquiv (v,finProdFinEquiv (i,j)))

end Isolated

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
