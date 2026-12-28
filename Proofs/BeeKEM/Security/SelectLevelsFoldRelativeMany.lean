module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelativeSpread

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

namespace Relative

open Pinned (Schedule Precise selectFlex selectRaw FlexOnly RawOnly)

open Finset

variable {a b z n : Nat} {d : Target.Selectors m q} {s : Pinned.Schedule q} {W : Law m}

theorem Spread.many (ok : Spread a b d s W) (small : n ≤ z^b)
    (f : Fin n → Pool m q b z) :
    let k := s.win z
    (z:ℝ≥0∞)^b * (W z k).value (fun t ↦ event d z k t ∧
      ∃ i, serves d z k (f i).val t) ≤ (W z k).value (event d z k) := by
  intro k
  let μ := W z k
  let M := μ.value (event d z k)
  let p := fun i : Fin n ↦ fun t ↦ event d z k t ∧ serves d z k (f i).val t
  let r := fun t ↦ event d z k t ∧ ∃ i, serves d z k (f i).val t
  have bound : μ.value r ≤ ∑ i, μ.value (p i) := by
    refine (μ.mono ?_).trans (μ.exists_le p univ)
    rintro t ⟨yes,i,hit⟩
    exact ⟨i,mem_univ _,yes,hit⟩
  by_cases one : 1 ≤ z
  · apply (ENNReal.mul_le_mul_iff_right
      (show (z:ℝ≥0∞)^b ≠ 0 by positivity) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top z))).mp
    rw [← mul_assoc,← pow_add]
    refine (mul_le_mul_right bound _).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin n, M := sum_le_sum fun i _ ↦ (ok z).2 (f i)
      _ = (n:ℝ≥0∞) * M := by simp [nsmul_eq_mul]
      _ ≤ (z:ℝ≥0∞)^b * M := mul_le_mul_left (by exact_mod_cast small) _
  have sm : (z:ℝ≥0∞) ≤ 1 := by exact_mod_cast (by omega : z ≤ 1)
  exact (mul_le_mul_left (pow_le_one₀ bot_le sm) _).trans
    (by rw [one_mul]; exact μ.mono fun _ h ↦ h.1)

theorem Spread.directory (ok : Spread a b d s W) (B : Rules m q)
    (small : B.size z ≤ z^b) (fast : ∀ i, (B.read z (s.win z) i).Within (budget q b z)) :
    (z:ℝ≥0∞)^b * (W z (s.win z)).value (covered d (event d) B z (s.win z)) ≤
      (W z (s.win z)).value (event d z (s.win z)) :=
  ok.many small (fun i ↦ ⟨⟨B.entry z (s.win z) i,B.read z (s.win z) i⟩,fast i⟩)

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
