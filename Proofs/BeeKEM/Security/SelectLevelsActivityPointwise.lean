module

public import Proofs.BeeKEM.Security.SelectLevelsActivityPrior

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

def possible (d : Target.Selectors m q) (D : Prior m q) (a : Nat) : PublicEvent m :=
  fun z k t ↦ 1 ≤ ((z^a+1 : Nat) : ℝ) * chance d D z k t

theorem possible_common (d : Target.Selectors m q) (D : Prior m q) (a : Nat) :
    Admission.Common d (possible d D a) :=
  common_of_detector (D := D) (scale a).poly (scale a).pos (fun _ _ _ _ _ yes _ ↦ yes)

def somePrior (d : Target.Selectors m q) (D : Nat → Prior m q) (a : Nat) : PublicEvent m :=
  fun z k t ↦ ∃ n ≤ a, possible d (D n) a z k t

theorem union_common (pm : PolyBound m) (pq : PolyBound q)
    (common : ∀ a, Admission.Common d (I a)) (a : Nat) :
    Admission.Common d (fun z k t ↦ ∃ n ≤ a, I n z k t) := by
  induction a with
  | zero => simpa using common 0
  | succ a ih =>
    have eq : (fun z k t ↦ ∃ n ≤ a+1, I n z k t) =
        (fun z k t ↦ (∃ n ≤ a, I n z k t) ∨ I (a+1) z k t : PublicEvent m) := by
      funext z k t
      apply propext
      constructor
      · rintro ⟨n,h,mem⟩
        rcases Nat.eq_or_lt_of_le h with rfl|lt
        · exact Or.inr mem
        exact Or.inl ⟨n,Nat.le_of_lt_succ lt,mem⟩
      rintro (⟨n,le,mem⟩|mem)
      · exact ⟨n,Nat.le_succ_of_le le,mem⟩
      exact ⟨a+1,le_rfl,mem⟩
    rw [eq]
    exact common_or pm pq ih (common _)

theorem some_common (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (D : Nat → Prior m q) (a : Nat) :
    Admission.Common d (somePrior d D a) :=
  union_common (I := fun n ↦ possible d (D n) a) pm pq (fun _ ↦ possible_common ..) a

def pointwise (d : Target.Selectors m q) (D : Nat → Prior m q)
    (U : Nat → Nat) (p : PublicEvent m) :=
  ∀ z k t, p z k t → high d U z k t ∧
    ∀ n ≤ U z, ((z^(U z)+1 : Nat) : ℝ) * chance d (D n) z k t < 1

theorem restricts.pointwise {D : Nat → Prior m q} (ok : restricts d (somePrior d D) U p) :
    pointwise d D U p := by
  intro z k t yes
  obtain ⟨big,no⟩ := ok z k t yes
  exact ⟨big,fun n hn ↦ lt_of_not_ge fun le ↦ no (U z) le_rfl ⟨n,hn,le⟩⟩

theorem pointwise.eventually {D : Nat → Prior m q} (ok : pointwise d D U p)
    (rise : Growing U) (n : Nat) {B : Nat → Nat} (poly : PolyBound B) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → (B z : ℝ) * chance d (D n) z k t < 1 := by
  obtain ⟨l,start⟩ := superpoly rise poly
  obtain ⟨w,inc⟩ := rise.2.2 n
  refine ⟨max l w,fun z hz k t yes ↦ ?_⟩
  obtain ⟨hl,hw⟩ := max_le_iff.mp hz
  have pos : 0 ≤ chance d (D n) z k t := by
    unfold chance Fractional.Lottery.hit
    apply sum_nonneg
    intro j _
    split
    · exact (D n z k).nonneg j
    exact le_rfl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (start z hl).le) pos) ((ok z k t yes).2 n (inc z hw))

end Exclusion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
