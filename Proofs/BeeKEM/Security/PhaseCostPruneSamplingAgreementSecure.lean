module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingAgreementDraw
public import Proofs.BeeKEM.Security.OracleUnaryPrimitives
public import Proofs.BeeKEM.Security.VaryProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

open IdealSecret Wide Wide.Select MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

namespace Setup

variable {P : Nat → Suite} {bits : Nat → Nat} (A : Setup P bits)
variable (m q h : Nat → Nat)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK]

noncomputable def agreementError (hh : ∀ z, 0 < h z) (z : Nat) : ℝ≥0∞ :=
  draws (A.S z) (m z) (q z) (h z)
    {x | ¬ Agreement.Universal (hh z) (A.K z) (A.e z) x}

structure Operational (hh : ∀ z, 0 < h z) : Prop where
  rare : Negligible (A.rejection m q h)
  verified : ∀ z i, A.verify m q h z i = true →
    Agreement.Universal (hh z) (A.K z) (A.e z) (A.T.draws m q h z i)
  protocol : Negligible (A.agreementError m q h hh)

theorem operational (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible (A.rejection m q h)) : A.Operational m q h hh := by
  refine ⟨small,fun z ↦ A.verified m q h z (hh z) (room z),small.mono ?_⟩
  intro z
  have : Countable (P z).SK := (A.e z).injective.countable
  have : Countable (P z).DK := (A.key z).injective.countable
  rw [agreementError,← (A.draw_law m q h z).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply measure_mono
  intro i bad
  change A.verify m q h z i = false
  rw [← Bool.not_eq_true]
  exact fun good ↦ bad (A.verified m q h z (hh z) (room z) i good)

variable {m q h}

theorem operational_of_actual {hh : ∀ z, 0 < h z}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible (fun z ↦ RoundTrip.actualError (A.S z))) :
    A.Operational m q h hh :=
  A.operational _ _ _ hh room
    ((small.mul_poly (Wide.Correct.factor_poly pm pq ph)).mono (A.rejection_bound m q h))

theorem operational_of_worst (pm : PolyBound m) (pq : PolyBound q)
    (small : Negligible A.worst) :
    A.Operational m q (Varying.height q) (Varying.positive q) :=
  A.operational_of_actual pm pq (Varying.poly_height pq) (fun _ ↦ Nat.le_succ _)
    (small.mono A.actual_le_worst)

def Tested (q : Nat → Nat) : Prop :=
  Oracle.RandomBits.Unary.HKR A.S A.T q
    (RoundTrip.includeTest A.T A.e (fun _ ↦ False))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK] in
theorem tested {H : Oracle.RandomBits.KeysClass P}
    (hk : Oracle.RandomBits.Unary.HKR A.S A.T q (RoundTrip.includeTest A.T A.e H)) :
    A.Tested q := by
  rintro a ⟨v,yes,fast,rfl⟩ time
  exact hk _ ⟨v,.inl (yes.resolve_right id),fast,rfl⟩ time

theorem functional (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (correct : Negligible A.error) (hk : A.Tested q) :
    A.Operational m q (Varying.height q) (Varying.positive q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have cap : Oracle.RandomBits.Unary.Stabilizes
      (fun z ↦ keyGap (A.S z).pairs (A.S z).keys) (fun z ↦ q z+2) (fun _ ↦ False) :=
    fun _ nope ↦ False.elim nope
  have full := Oracle.RandomBits.Unary.HKR.full pq (A.fast ok) A.law
    (Oracle.RandomBits.Unary.add_checker cap) hk
  exact A.operational_of_actual pm pq (Varying.poly_height pq) (fun _ ↦ Nat.le_succ _)
    (RoundTrip.actual_small ok.bits (A.fast ok) A.law full (A.correct correct))

end Setup

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
