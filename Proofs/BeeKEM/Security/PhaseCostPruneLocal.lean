module

public import Proofs.BeeKEM.Security.PhaseCostPruneActual
public import Proofs.BeeKEM.Security.OracleUnaryPrimitives

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} (A : Setup P bits)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def Check : Prop :=
  Negligible fun z ↦ ENNReal.ofReal
    (keyGap (A.S z).pairs (A.S z).keys (RoundTrip.auditor A.T A.e z 1))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem check_of_hkr (ok : A.Fast) (pq : PolyBound q) {H : KeysClass P}
    (hk : Unary.HKR A.S A.T q (RoundTrip.includeTest A.T A.e H)) : A.Check := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  let only := RoundTrip.includeTest A.T A.e (fun _ ↦ False)
  have sub : Unary.HKR A.S A.T q only := by
    rintro t ⟨v,admit,cost,eq⟩
    exact hk t ⟨v,admit.imp_right False.elim,cost,eq⟩
  have cap : Unary.Stabilizes (fun z ↦ keyGap (A.S z).pairs (A.S z).keys)
      (fun z ↦ q z + 2) only :=
    Unary.add_checker (fun _ no ↦ no.elim)
  have test := sub.full pq (A.fast ok) A.law cap (RoundTrip.auditor A.T A.e)
    (Or.inl rfl) (RoundTrip.timed ok.bits (A.fast ok))
  exact test.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)

theorem from_check (ok : A.Fast) (hk : A.Check) (correct : Negligible A.error) :
    Negligible A.honestError := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have test : HKR A.S (RoundTrip.includeTest A.T A.e (fun _ ↦ False)) := by
    rintro v (rfl|no) _
    · exact ⟨_,hk,fun _ _ _ ↦ le_rfl⟩
    · exact no.elim
  rw [funext A.honest_eq]
  exact RoundTrip.actual_small ok.bits (A.fast ok) A.law test (A.correct correct)

theorem from_hkr (ok : A.Fast) (pq : PolyBound q) {H : KeysClass P}
    (hk : Unary.HKR A.S A.T q (RoundTrip.includeTest A.T A.e H))
    (correct : Negligible A.error) : Negligible A.honestError :=
  A.from_check ok (A.check_of_hkr ok pq hk) correct

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup
