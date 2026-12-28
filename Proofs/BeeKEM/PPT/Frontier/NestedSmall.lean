module

public import Proofs.BeeKEM.PPT.Frontier.EndAccuracy

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private
open Phase.Private.Window.Sampler.Bucket (half half_poly)
open Oracle.RandomBits (clipped)
open Residual (magnitude)

theorem add_small {u v w : Residual.Amount} (eq : ∀ z k, u z k = v z k + w z k)
    (hv : UniformSmall (magnitude v)) (hw : UniformSmall (magnitude w)) :
    UniformSmall (magnitude u) := by
  refine (hv.add hw).mono fun z k _ ↦ ?_
  simp only [magnitude, eq z k, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

private theorem of_half {u v : Residual.Amount} {q : Nat → Nat} (pq : PolyBound q)
    (eq : ∀ z k, u z k = (half (q z) : ℝ) * v z k)
    (ok : UniformSmall (magnitude v)) : UniformSmall (magnitude u) := by
  refine (ok.mul_poly (half_poly pq)).mono fun z k _ ↦ ?_
  simp only [magnitude, eq z k, abs_mul, Nat.abs_cast,
    ENNReal.ofReal_mul (show 0 ≤ (half (q z) : ℝ) by positivity), ENNReal.ofReal_natCast, le_refl]

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_of_single (hh : ∀ z, 0 < h z) (S : Setup P bits) (q : Nat → Nat)
    (B : Nat → Phase.Private.Original P bits m σ r) (pq : PolyBound q)
    (ok : UniformSmall (magnitude fun z k ↦ totalRaw m q h hh S
      (Single.raw q (B (clipped q z k)) (clipped q z k)) z k)) :
    UniformSmall (magnitude fun z k ↦ totalRaw m q h hh S (B (clipped q z k)) z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine of_half pq ?_ ok
  intro z k
  rw [EndClient.raw_clip hh S _ q z k, Single.raw_total, EndClient.raw_clip hh S _ q z k]

theorem flex_of_single (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (U : Nat → Tagged P bits m q σ r) (pq : PolyBound q)
    (ok : UniformSmall (magnitude fun z k ↦ totalFlex hh S
      (Single.flex (U (clipped q z k)) (clipped q z k)) z k)) :
    UniformSmall (magnitude fun z k ↦ totalFlex hh S (U (clipped q z k)) z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine of_half pq ?_ ok
  intro z k
  rw [EndClient.flex_clip hh S _ z k, Single.flex_total, EndClient.flex_clip hh S _ z k]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces
