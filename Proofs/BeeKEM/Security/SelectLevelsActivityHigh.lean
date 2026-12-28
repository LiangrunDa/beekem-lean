module

public import Proofs.BeeKEM.Security.SelectLevelsActivityCut

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Exclusion

open Attention (Law Diffuse eligible mass)
open Finset

variable {W : Law m} {p r : PublicEvent m} {d : Target.Selectors m q}
    {I : Nat → PublicEvent m} {U : Nat → Nat}

open Replay.Ranked (adds)
open LeafChoice (blocked)
open Participation (silent)
open Activity (fee_adds fee_history)

def scale (a : Nat) : IntervalBudget :=
  ⟨_,(show PolyBound (fun z ↦ z^a) from ⟨a,0,fun _ _ ↦ le_rfl⟩).add
    (PolyBound.const 1),fun _ ↦ Nat.succ_pos _⟩

def charges (d : Target.Selectors m q) (a : Nat) := (scale a).fits d

def high (d : Target.Selectors m q) (U : Nat → Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    let A := adds t (i.val+1)
    let B := (blocked k t).card
    let X := (Activity.earlier i t).card
    let L := Nat.log 2 (z^(U z)+1)
    z^(U z)+1 < Intervals.fee (Varying.positive q z) k i t ∧
    L < 4*A+3+B+X ∧
    (0 < k → TracePlan.SingleEntry t → L < 4*(A+1)+2*X+(silent i t).card)

theorem large {N b : Nat} (le : N+1 < 2^b) : Nat.log 2 (N+1) < b :=
  Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) le

theorem avoids_high {z k : Nat} {t : Transcript (User (m z))}
    (ok : Attention.eligible d z k t) (no : avoids (charges d) U z k t) : high d U z k t := by
  obtain ⟨_,run,hit,_,_⟩ := ok
  have big : z^(U z)+1 < Intervals.fee (Varying.positive q z) k (d z).2.2.1 t :=
    lt_of_not_ge fun paid ↦ no (U z) le_rfl (fun _ _ _ ↦ paid)
  exact ⟨big,large (big.trans_le (fee_adds run hit)),
    fun pos once ↦ large (big.trans_le (fee_history run hit pos once))⟩

theorem charges_common (d : Target.Selectors m q) (pm : PolyBound m) (pq : PolyBound q)
    (a : Nat) : Admission.Common d (charges d a) :=
  (scale a).common pm pq d

theorem superpoly {B : Nat → Nat} (rise : Growing U) (poly : PolyBound B) :
    ∃ N, ∀ z ≥ N, B z < z^(U z)+1 := by
  obtain ⟨a,l,cap⟩ := poly
  obtain ⟨w,start⟩ := rise.2.2 a
  refine ⟨max 1 (max l w),fun z hz ↦ ?_⟩
  obtain ⟨one,lo⟩ := max_le_iff.mp hz
  obtain ⟨big,late⟩ := max_le_iff.mp lo
  exact Nat.lt_succ_of_le ((cap z big).trans (Nat.pow_le_pow_right one (start z late)))

theorem superlog {B : Nat → Nat} (rise : Growing U) (lg : Cover.Logarithmic B) :
    ∃ N, ∀ z ≥ N, B z ≤ Nat.log 2 (z^(U z)+1) := by
  obtain ⟨N,high⟩ := superpoly rise (Cover.log_iff.mp lg)
  exact ⟨N,fun z hz ↦ Nat.le_log_of_pow_le (by decide) (high z hz).le⟩

end Exclusion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
