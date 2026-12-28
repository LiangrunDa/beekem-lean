module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerWitness

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide
open HeldOut (Trace)
open IdealSecret SingleChallenge
open Cost (Tick)
open LocalCycles (pattern names Reached choices)
open LocalCycles.Meter

variable {m n k q p d : Nat} {P : Suite} {Ω : Type}

open MeasureTheory
open Growing.RepeatedRecovery.Broadcast.Adaptive (bit_uniform)

variable [MeasurableSpace Ω] (μ : Measure Ω) (n : Nat)

theorem law_replies (E : Set Ω) (work : List (User m)) :
    (law μ (uniform (n+1))).real (E ×ˢ replies n work) =
      μ.real E * ((1 / 2^(n+1))^work.length * (1/2)) := by
  rw [measureReal_def,replies,law_cylinder _ _ _ _ _
    (fun _ _ ↦ Set.to_countable _ |>.measurableSet),Finset.prod_range_succ,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_prod]
  apply congrArg (μ.real E * ·)
  have last : ballotAt n work work.length = {v | v 0 = true} :=
    dite_eq_right (lt_irrefl _)
  rw [last]
  refine congrArg₂ (· * ·) ?_ (bit_uniform (n := n) true)
  have eq (j : Nat) (mem : j ∈ Finset.range work.length) :
      ((uniform (n+1)) (ballotAt n work j)).toReal = 1 / 2^(n+1) := by
    rw [ballotAt,dite_eq_left (Finset.mem_range.mp mem)]
    exact uniform_real_singleton _
  rw [Finset.prod_congr rfl eq,Finset.prod_const,Finset.card_range]

namespace Ballot

variable {n} [IsProbabilityMeasure μ] (B : Ballot P n m)
    (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1)) (k : Nat)
    (work : List (User m))

def allowed : Set Ω := {x | (B.team D x).allows k work}

def successful : Set (Coins Ω (Bits (n+1))) :=
  {ω | Evidence k work (B.play D f k ω.1 ω.2)}

theorem lower (room : m+1 ≤ 2^(n+1)) :
    μ.real (B.allowed D k work) * ((1 / 2^(n+1))^work.length * (1/2)) ≤
      (law μ (uniform (n+1))).real (B.successful D f k work) := by
  rw [←law_replies]
  exact measureReal_mono fun _ h ↦ B.authentic D f room h.1 h.2

theorem upper :
    (law μ (uniform (n+1))).real (B.successful D f k work) ≤
      μ.real (B.allowed D k work) := by
  have sub : B.successful D f k work ⊆ B.allowed D k work ×ˢ Set.univ :=
    fun _ h ↦ ⟨B.required D f h,Set.mem_univ _⟩
  exact (measureReal_mono (μ := law μ (uniform (n+1))) sub).trans
    (by simp [law])

theorem support_iff (room : m+1 ≤ 2^(n+1)) :
    0 < (law μ (uniform (n+1))).real (B.successful D f k work) ↔
      0 < μ.real {x | (B.team D x).allows k work} := by
  refine ⟨fun hit ↦ hit.trans_le (B.upper μ D f k work),fun hit ↦ ?_⟩
  exact lt_of_lt_of_le (mul_pos hit (by positivity)) (B.lower μ D f k work room)

theorem repeated (room : m+1 ≤ 2^(n+1))
    (ok : ∀ x, (B.team D x).allows k work) :
    0 < (law μ (uniform (n+1))).real (B.successful D f k work) := by
  have full : {x | (B.team D x).allows k work} = Set.univ := Set.eq_univ_of_forall ok
  rw [B.support_iff μ D f k work room,full]
  simp

end Ballot

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
