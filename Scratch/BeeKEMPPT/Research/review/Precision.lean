import Proofs.BeeKEM.PPT.Frontier.PolarGains
import Proofs.BeeKEM.PPT.Frontier.AfterFinal

namespace BeeKEM.Composition

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean)
open MeasureTheory IdealSecret SingleChallenge Batch.Path Classical

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Tagged P bits m q σ r}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}

open scoped ENNReal
open Oracle.RandomBits (clipped clipped_pos clipped_le)

theorem precision_bridge (p : Inputs S W m q r)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
    (est : ∀ d : Nat, ∃ R e : Nat → Nat → ℝ,
       UniformSmall (Residual.magnitude e) ∧
       ∃ l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z + 2 →
         |totalFlex (Varying.positive q) S T z k - R z k| ≤
             1 / (2 * ((z : ℝ) + 1)^d) + |e z k| ∧
         |R z k| ≤ 1 / (2 * ((z : ℝ) + 1)^d)) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room err p,
    Levels.Family.flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T,
    Phase.Private.flex_eq, UniformSmall.iff_accuracy]
  intro d
  obtain ⟨R,e,es,l,le⟩ := est (d+1)
  have numeric : Accuracy (d+1)
      (fun z _ ↦ ENNReal.ofReal (1 / ((z : ℝ) + 1) ^ (d+1))) := by
    refine ⟨0,fun z _ _ _ ↦ ?_⟩
    rw [← ENNReal.ofReal_natCast z, ← ENNReal.ofReal_pow (Nat.cast_nonneg z),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one, ← mul_div_assoc,
      mul_one, div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  obtain ⟨j,hj⟩ := numeric.add (es.accuracy (d+1))
  refine ⟨max j l,fun z hz k hk ↦ ?_⟩
  obtain ⟨hjz,hlz⟩ := max_le_iff.mp hz
  have hck := clipped_pos q z hk
  have huf := hj z hjz _ hck
  have hpt := le z hlz _ hck (clipped_le q z k)
  let D := totalFlex (Varying.positive q) S T
  have htr := abs_sub_le (D z (clipped q z k)) (R z (clipped q z k)) 0
  rw [sub_zero, sub_zero] at htr
  have aux : |D z (clipped q z k)| ≤
      1 / ((z : ℝ) + 1) ^ (d+1) + |e z (clipped q z k)| := by
    have hh' := htr.trans (add_le_add hpt.1 hpt.2)
    refine hh'.trans_eq ?_
    simp only [one_div, mul_inv_rev]
    ring
  unfold Residual.magnitude
  rw [EndClient.flex_clip (Varying.positive q) S T z k]
  have bound := ENNReal.ofReal_le_ofReal aux
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _)] at bound
  exact (mul_le_mul_right bound _).trans huf

end BeeKEM.Composition
