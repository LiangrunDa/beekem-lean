module

public import Proofs.BeeKEM.Security.PhaseCostPruneLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal
open Live.Phase.Learning.Meter (Generator)
open Live.Wide.Select.Lottery.Retry (mean_const)

theorem weight_le_one (a : Nat) : weight a ≤ 1 := by
  rw [weight,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) a

theorem Unary.Machine.constant_le {A X : Type} (M : Machine A X)
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] {G : Generator X} (gen : G.Law μ)
    (p : Program A) {n : Nat} (pos : 0 < n) :
    (M.single (fun _ ↦ p) pos G).gap μ M.bit ≤ p.gap μ M.bit := by
  rw [M.gap_formula μ _ pos gen,mean_const pos,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_of_le_one_left (sq_nonneg _) (weight_le_one _)).trans ?_
  have le : p.gap μ M.bit ≤ 1 := by
    let ν := (IdealSecret.uniform p.width).prod μ
    have limit (s : Set (IdealSecret.Bits p.width × X)) : ν.real s ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans (by simp)
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_self _ measureReal_nonneg).trans (limit _),
      (sub_le_self _ measureReal_nonneg).trans (limit _)⟩
  rw [pow_two]
  exact mul_le_of_le_one_right (abs_nonneg _) le

end Proofs.BeeKEM.Security.Oracle.RandomBits

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup

open MeasureTheory
open scoped ENNReal
open Oracle.RandomBits

variable {P : Nat → Suite} {bits q : Nat → Nat} (A : Setup P bits)

theorem honest_perfect (ok : ∀ z x, A.failure z x = false) :
    ∀ z s, A.actualFailure z s = false := by
  intro z s
  let a := A.actual z s
  let k := (P z).share a.2.1.2 a.2.1.1.2
  have eq := ok z (s.1,A.key z k,s.2.2)
  simp only [failure,sample,Equiv.symm_apply_apply] at eq
  exact eq

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem check_rate_le (z : Nat) :
    ENNReal.ofReal (keyGap (A.S z).pairs (A.S z).keys (RoundTrip.auditor A.T A.e z 1)) ≤
      A.honestError z + A.error z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  let S := A.S z
  let G := (A.T.pairs z).both (A.T.coins z)
  have eq : keyGap S.pairs S.keys (RoundTrip.auditor A.T A.e z 1) =
      weight G.width * RoundTrip.difference S (A.e z) :=
    gap_eq G (RoundTrip.test (A.e z)) (S.pairs.prod S.coins)
      ((S.pairs.prod S.pairs).prod S.keys)
      (Learning.Meter.Generator.law_both _ _ (A.law.pairs z) (A.law.coins z))
      (fun b c x ↦ (c (Oracle.OneKey.Meter.challenge b x)).value)
  rw [A.honest_eq,A.error_eq,eq]
  refine (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (show 0 ≤ RoundTrip.difference S (A.e z) from abs_nonneg _)
      (weight_le_one _))).trans ?_
  rw [RoundTrip.difference,Oracle.Atomic.gap,Measure.real,Measure.real,
    RoundTrip.real,RoundTrip.ideal]
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le))
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)⟩

theorem check_iff (ok : A.Fast) (correct : Negligible A.error) :
    A.Check ↔ Negligible A.honestError :=
  ⟨fun test ↦ A.from_check ok test correct,fun honest ↦
    (honest.add correct).mono A.check_rate_le⟩

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem check_constant (q : Nat → Nat) (z : Nat) :
    keyGap (A.S z).pairs (A.S z).keys (Unary.translate (fun z ↦ Unary.key (P z))
      (Unary.keyGen A.T) (Unary.rangePos q) (RoundTrip.auditor A.T A.e) z) ≤
      keyGap (A.S z).pairs (A.S z).keys (RoundTrip.auditor A.T A.e z 1) := by
  have : Countable (P z).SK := (A.e z).injective.countable
  have : Countable (P z).DK := (A.key z).injective.countable
  let S := A.S z
  have law : (Unary.keyGen A.T z).Law ((S.pairs.prod S.pairs).prod S.keys) :=
    Learning.Meter.Generator.law_both _ _
      (Learning.Meter.Generator.law_both _ _ (A.law.pairs z) (A.law.pairs z)) (A.law.keys z)
  exact (Unary.key (P z)).constant_le _ law (RoundTrip.auditor A.T A.e z 1) (Unary.rangePos q z)

theorem checked_iff (ok : A.Fast) (pq : PolyBound q) (correct : Negligible A.error)
    (H : KeysClass P) :
    Unary.HKR A.S A.T q (RoundTrip.includeTest A.T A.e H) ↔
      Unary.HKR A.S A.T q H ∧ Negligible A.honestError := by
  constructor
  · intro hk
    refine ⟨?_,A.from_hkr ok pq hk correct⟩
    rintro t ⟨v,admit,cost,eq⟩
    exact hk t ⟨v,Or.inr admit,cost,eq⟩
  · rintro ⟨hk,honest⟩ t ⟨v,admit,cost,rfl⟩ timed
    rcases admit with rfl | core
    · have c := (A.check_iff ok correct).mpr honest
      unfold Check at c
      exact c.mono fun z ↦ ENNReal.ofReal_le_ofReal (A.check_constant q z)
    · exact hk _ ⟨v,core,cost,rfl⟩ timed

theorem checked_perfect (ok : A.Fast) (pq : PolyBound q) (perfect : ∀ z x, A.failure z x = false)
    (H : KeysClass P) :
    Unary.HKR A.S A.T q (RoundTrip.includeTest A.T A.e H) ↔ Unary.HKR A.S A.T q H := by
  rw [A.checked_iff ok pq (A.perfect perfect) H,and_iff_left (A.exact (A.honest_perfect perfect))]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup
