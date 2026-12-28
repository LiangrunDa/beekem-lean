module

public import Proofs.BeeKEM.Security.SelectLevelsSweepIncrement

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

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}
variable {R U : Nat → Nat} {a b : Nat}

noncomputable def sweep (W : Law m) (d : Target.Selectors m q) (b : Nat) : References m q :=
  ⟨fun z ↦ 2*z^b,(PolyBound.const 2).mul
    (show PolyBound (fun z ↦ z^b) from ⟨b,0,fun _ _ ↦ le_rfl⟩),
    fun z k j ↦ (W z k).pick (serves d z k) (eligible d z k) j.val⟩

theorem sweep_width (W : Law m) (d : Target.Selectors m q) (b z : Nat) :
    (sweep W d b).width z = 2*z^b := rfl

noncomputable def remaining (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) :
    PublicEvent m :=
  fun z k ↦ missed d (sweep W d (R z)) z k

theorem remaining_eq (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) (z k : Nat) :
    remaining W d R z k =
      (W z k).rest (serves d z k) (eligible d z k) (2*z^(R z)) :=
  ((W z k).rest_eq_miss _ _ _).symm

theorem remaining_sub (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) (z k t) :
    remaining W d R z k t → eligible d z k t :=
  fun h ↦ h.1

theorem remaining_mono {z k : Nat} (pos : 1 ≤ z) (le : R z ≤ U z)
    (t : Transcript (User (m z))) : remaining W d U z k t → remaining W d R z k t := by
  rw [remaining_eq,remaining_eq]
  exact (W z k).rest_le _ _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos le)) t

theorem incremental (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) (c : Single m q)
    (z k : Nat) :
    (z : ℝ≥0∞)^(R z) * mass q W (captured d (remaining W d R) c) z k ≤ 1 := by
  let j := clipped q z k
  change (z : ℝ≥0∞)^(R z) * (W z j).value
    (fun t ↦ remaining W d R z j t ∧ serves d z j (c z j) t) ≤ 1
  rw [remaining_eq,← Nat.cast_pow]
  exact (W z j).remainder _ _ _ _

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
