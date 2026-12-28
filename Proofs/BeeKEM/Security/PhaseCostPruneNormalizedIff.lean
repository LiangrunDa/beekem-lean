module

public import Proofs.BeeKEM.Security.PhaseCostPruneNormalized
public import Proofs.BeeKEM.Security.PhaseCostPruneUnaryCriterion

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Normalized

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Lottery (RawPolicy FlexPolicy)
open Oracle
open Residual (magnitude)
open FixedCoins (raw flex Bounded exactEnd)
open SingleChallenge
open Varying (height)
open Lottery.Audit (RawClass FlexClass)

variable {P : Nat → Suite} {σ : Nat → Type} {bits q N W : Nat → Nat}
    {J : Cuts q N} {D : Schedules J} {M : Nat}
    {F : Fields bits (fun _ ↦ M) q N W} {V : Programs F}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits) (ok : A.Fast) (pq : PolyBound q)
    (pn : PolyBound N) (pw : PolyBound W)
    (load : Timely D) (ready : Greedy.Meter.Ready V)

noncomputable def remaining (J : Cuts q N)
    (F : Fields bits (fun _ ↦ M) q N W)
    (f : ∀ z, Transform (Draw (P z) M (q z) (height q z)) (bits z))
    (X : Derived.Actors P bits (fun _ ↦ M) q) (r d : Nat) : Residual.Amount :=
  Prune.remainder J (Varying.positive q) A.K A.e A.S f X (Prune.Exact.plans (Cap.fields F) r d)
    (A.T.draws (fun _ ↦ M) q (height q)) (A.T.positive (fun _ ↦ M) q (height q))
    (trials (fun _ ↦ M) q (Many.Exact.groups (fun _ ↦ M) q W r d) W d)

include ok pq pn pw load ready

theorem raw_player {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Original.sharedClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Original.encryptionClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad)
    (r d : Nat) (X : Wide.Actors P bits (fun _ ↦ M)) (allow : RawClass Z q X) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    L.experiment.Indistinguishable X ↔ UniformSmall (magnitude (remaining A J F
      (fun _ ↦ Data.unchanged) (fun z _ ↦ X z) r d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have stable : ∀ i d, RandomBits.SameTraining ((catalog V pq pw ready) i d).plan J P (height q) :=
    fun i d ↦ RandomBits.exact_training (Cap.stable F) i d
  obtain ⟨C,actor,rfl⟩ := allow
  have eq := Unary.raw_criterion (U := catalog V pq pw ready) (D := D)
    (hh := Varying.positive q) (Z := Z) A ok (PolyBound.const M) pq (Varying.poly_height pq) pn
    (fun _ ↦ Nat.lt_succ_self _) load stable hk se out base actor r d
  exact ⟨fun h ↦ eq.mp h.2, fun h ↦ ⟨(protocol q (height q) (Varying.positive q) A.K A.e A.S M).observable _,eq.mpr h⟩⟩

theorem raw_iff {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Original.sharedClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Original.encryptionClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad)
    (r d : Nat) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    L.experiment.Secure (RawClass Z q) ↔ ∀ X, RawClass Z q X →
      UniformSmall (magnitude (remaining A J F
      (fun _ ↦ Data.unchanged) (fun z _ ↦ X z) r d)) := by
  have each := raw_player (Z := Z) (D := D) (V := V) A ok pq pn pw load ready hk se out base r d
  exact ⟨fun h X allow ↦ (each X allow).mp (h X allow),
    fun h X allow ↦ (each X allow).mpr (h X allow)⟩

theorem flex_player {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Tagged.sharedClass A.T
      (flex (catalog V pq pw ready) D A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Tagged.encryptionClass A.T
      (flex (catalog V pq pw ready) D A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad)
    (r d : Nat) (X : Derived.Static P bits M q) (allow : FlexClass Z (Derived.actors X)) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    L.Indistinguishable X ↔ UniformSmall (magnitude (remaining A J F
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Derived.actors X) r d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have stable : ∀ i d, RandomBits.SameTraining ((catalog V pq pw ready) i d).plan J P (height q) :=
    fun i d ↦ RandomBits.exact_training (Cap.stable F) i d
  obtain ⟨C,actor,same⟩ := allow
  dsimp only
  rw [Derived.indistinguishable_iff,←same]
  have eq := Unary.flex_criterion (U := catalog V pq pw ready) (D := D)
    (hh := Varying.positive q) (Z := Z) A ok (PolyBound.const M) pq (Varying.poly_height pq) pn
    (fun _ ↦ Nat.lt_succ_self _) load stable hk se base actor r d
  exact eq

theorem flex_iff {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Tagged.sharedClass A.T
      (flex (catalog V pq pw ready) D A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Tagged.encryptionClass A.T
      (flex (catalog V pq pw ready) D A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad)
    (r d : Nat) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    L.Secure (fun X ↦ FlexClass Z (Derived.actors X)) ↔ ∀ X, FlexClass Z (Derived.actors X) →
      UniformSmall (magnitude (remaining A J F
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Derived.actors X) r d)) := by
  have each := flex_player (Z := Z) (D := D) (V := V) A ok pq pn pw load ready hk se base r d
  exact ⟨fun h X allow ↦ (each X allow).mp (h X allow),
    fun h X allow ↦ (each X allow).mpr (h X allow)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Normalized
