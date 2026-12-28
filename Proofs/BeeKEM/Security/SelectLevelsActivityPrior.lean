module

public import Proofs.BeeKEM.Security.SelectLevelsActivityLottery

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

open Replay.Mixed (Seed)

abbrev Prior (m q : Nat → Nat) :=
  ∀ z, Nat → Fractional.Lottery (Seed (m z) (q z) (height q z))

noncomputable def chance (d : Target.Selectors m q) (D : Prior m q)
    (z k : Nat) (t : Transcript (User (m z))) : ℝ :=
  (D z k).hit fun c ↦ Attention.serves d z k c t

def detects (d : Target.Selectors m q) (D : Prior m q)
    (B : Nat → Nat) (p : PublicEvent m) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, p z k t → Attention.eligible d z k t →
    1 ≤ (B z : ℝ) * chance d D z k t

noncomputable def fromTable (C : References m q) : Prior m q :=
  fun z k ↦
    ⟨C.width z,C.table z k,fun _ ↦ ((C.width z : ℝ)+1)⁻¹,fun _ ↦ by positivity,by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)⟩

theorem from_table {C : References m q} {z k : Nat} {t : Transcript (User (m z))}
    (yes : ∃ a, Attention.serves d z k (C.table z k a) t) :
    1 ≤ ((C.width z + 1 : Nat) : ℝ) * chance d (fromTable C) z k t := by
  classical
  obtain ⟨a,ok⟩ := yes
  have le : ((C.width z : ℝ)+1)⁻¹ ≤ chance d (fromTable C) z k t := by
    unfold chance fromTable Fractional.Lottery.hit
    have self := single_le_sum (s := univ)
      (f := fun j ↦ if Attention.serves d z k (C.table z k j) t then
        ((C.width z : ℝ)+1)⁻¹ else 0) (fun _ _ ↦ by split <;> positivity) (mem_univ a)
    simpa only [ok,ite_true] using self
  push_cast
  exact (mul_inv_cancel₀ (by positivity : (C.width z : ℝ)+1 ≠ 0)).ge.trans
    (mul_le_mul_of_nonneg_left le (by positivity))

theorem common_of_detector {D : Prior m q} {B : Nat → Nat} (poly : PolyBound B)
    (pos : ∀ z, 0 < B z) (yes : detects d D B p) : Admission.Common d p := by
  apply Admission.zero_iff.mpr
  refine ⟨B,poly,pos,fun z k hk cap ↦ ?_⟩
  apply (D z k).batch (Density.bits_pos ..) (pos z)
  intro t need
  refine (yes z k hk cap t need.1 ⟨trivial,need.2⟩).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (D z k).mono fun _ serves ↦ (Density.serves_zero need.2.1).mpr serves

theorem fractional_iff (pm : PolyBound m) (pq : PolyBound q) :
    Admission.Common d p ↔ ∃ (D : Prior m q) (B : Nat → Nat),
      PolyBound B ∧ (∀ z, 0 < B z) ∧ detects d D B p := by
  constructor
  · intro ok
    obtain ⟨C,all⟩ := (Admission.common_iff pm pq).mp ok
    exact ⟨fromTable C,_,C.poly.add (PolyBound.const 1),fun _ ↦ Nat.succ_pos _,
      fun z k pos cap t yes need ↦ from_table (all z k pos cap t ⟨yes,need.2⟩)⟩
  rintro ⟨_,_,poly,pos,yes⟩
  exact common_of_detector poly pos yes

end Exclusion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
