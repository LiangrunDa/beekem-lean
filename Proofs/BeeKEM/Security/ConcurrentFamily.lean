module

public import Proofs.BeeKEM.Security.ConcurrentCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Concurrent

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal

variable {U : Type} [DecidableEq U] {Ω : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (Ω z)] (D : ∀ z, Data U (Ω z) (P z) (bits z))
    (μ : ∀ z, Measure (Ω z)) [∀ z, IsProbabilityMeasure (μ z)]
    [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]
    {A : Players U P bits} {q h : Nat → Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem small_positions (L : ∀ z, Nat → Reduction U (P z) (μ z) (bits z) (q z) (h z))
    (poly : PolyBound h)
    (nike : UniformSmall (fun z k ↦ (L z k).hk (D z) (A z) k))
    (enc : UniformSmall (fun z k ↦ (L z k).se (D z) (A z) k))
    (out : UniformSmall (fun z k ↦ (L z k).output (D z) (A z) k))
    (err : UniformSmall (fun z k ↦ (L z k).error (D z) (A z) k)) :
    UniformSmall ((protocol D μ).positions A q) := by
  have tests := (nike.add enc).mul_poly ((PolyBound.const 2).mul poly)
  refine ((tests.add out).add (err.mul_poly (PolyBound.const 2))).mono ?_
  intro z k _
  simp only [Nat.cast_ofNat]
  exact (L z k).bound (D z) (A z) k

theorem main {efficient : Players U P bits → Prop}
    (tests : ∀ A, efficient A → ∃ q h ε, ∃ L :
      ∀ z, Nat → Reduction U (P z) (μ z) (bits z) (q z) (h z),
      (∀ z, Game.QueryBound (A z) (q z)) ∧ PolyBound q ∧ PolyBound h ∧
      UniformSmall (fun z k ↦ (L z k).hk (D z) (A z) k) ∧
      UniformSmall (fun z k ↦ (L z k).se (D z) (A z) k) ∧
      UniformSmall (fun z k ↦ (L z k).output (D z) (A z) k) ∧
      UniformSmall (fun z k ↦ (L z k).error (D z) (A z) k) ∧
      (protocol D μ).CallErrors A q ε ∧ Negligible ε) :
    (protocol D μ).experiment.Secure efficient ∧
      ∀ A, efficient A → ((protocol D μ).runs A).Correct (protocol D μ).experiment.law := by
  apply of_positions
  intro B hb
  obtain ⟨m, d, ε, L, lim, pm, pd, hn, he, ho, er, bad, ne⟩ := tests B hb
  exact ⟨m, ε, lim, pm, small_positions D μ L pd hn he ho er, bad, ne⟩

end Proofs.BeeKEM.Security.Live.Concurrent
