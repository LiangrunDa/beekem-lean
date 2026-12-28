module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeAll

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

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable {W : Law m} {d : Target.Selectors m q} {p v : PublicEvent m}
    {R : Nat → Nat} {z k : Nat} {t : Transcript (User (m z))}

variable {B : Nat → Rules m q} {D : Nat → Source m q}

def Narrow (d : Target.Selectors m q) (f : Nat → Nat → ℝ≥0∞) : Prop :=
  ∀ U, Growing U → UniformSmall fun z k ↦ if U z * (k+1) ≤ (d z).2.2.1.val then f z k else 0

theorem narrow_of_small (d : Target.Selectors m q) {f : Nat → Nat → ℝ≥0∞}
    (small : UniformSmall f) : Narrow d f := by
  intro U _
  refine small.mono fun z k _ ↦ ?_
  split
  · exact le_rfl
  exact bot_le

theorem unclipped {u : Nat} (le : u * (clipped q z k+1) ≤ (d z).2.2.1.val) :
    u * (k+1) ≤ (d z).2.2.1.val := by
  rcases Nat.eq_zero_or_pos u with rfl|pos
  · simp
  have bound := (Nat.le_mul_of_pos_left _ pos).trans le
  have lt := (d z).2.2.1.isLt
  change min k (q z+2) + 1 ≤ _ at bound
  have small : k ≤ q z + 2 := by omega
  rwa [show clipped q z k = k from min_eq_left small] at le

theorem Core.support (yes : Core B D W d p) {c : Nat}
    (cap : ∀ z k t, p z k t → (exposed t).card ≤ c) :
    ∃ U, Growing U ∧ ∀ z k t, p z (clipped q z k) t → U z * (k+1) ≤ (d z).2.2.1.val := by
  obtain ⟨_,R,rise,hard⟩ := yes
  let U := fun z ↦ R z - c
  have grow : Growing U := by
    refine ⟨fun _ _ le ↦ Nat.sub_le_sub_right (rise.1 le) _,
      fun z ↦ (Nat.sub_le ..).trans (rise.2.1 z),fun a ↦ ?_⟩
    obtain ⟨n,late⟩ := rise.2.2 (a+c)
    exact ⟨n,fun z hz ↦ Nat.le_sub_of_add_le (late z hz)⟩
  refine ⟨U,grow,fun z k t h ↦ unclipped ?_⟩
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp
  have more := (hard z _ t h).exposure
  have few := cap z _ t h
  apply Nat.sub_le_iff_le_add.mpr
  rw [Nat.add_comm]
  exact more.le.trans (Nat.add_le_add_right few _)

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
