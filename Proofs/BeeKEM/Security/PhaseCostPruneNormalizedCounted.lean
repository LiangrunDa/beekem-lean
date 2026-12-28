module

public import Proofs.BeeKEM.Security.PhaseCostPruneNormalizedComplete
public import Proofs.BeeKEM.Security.PhaseCostPruneUnaryCounted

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

open Wide.Select.Meter (Actor)

def records (J : Cuts q N)
    (F : Fields bits (fun _ ↦ M) q N W)
    (f : ∀ z, Transform (Draw (P z) M (q z) (height q z)) (bits z))
    (X : Derived.Actors P bits (fun _ ↦ M) q) (r d : Nat) :=
  Tally.poll J (Varying.positive q) A.K A.e f X (Prune.Exact.plans (Cap.fields F) r d)
    (A.T.draws (fun _ ↦ M) q (height q)) (A.T.positive (fun _ ↦ M) q (height q))
    (trials (fun _ ↦ M) q (Many.Exact.groups (fun _ ↦ M) q W r d) W d)

theorem finite_iff
    (f : ∀ z, Transform (Draw (P z) M (q z) (height q z)) (bits z))
    (X : Derived.Actors P bits (fun _ ↦ M) q) (r d : Nat)
    (lim : ∀ z a, Game.QueryBound (X z a) (q z+1)) :
    UniformSmall (magnitude (remaining A J F f X r d)) ↔
      Tally.FiniteBalance q (records A J F f X r d) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  exact Tally.finite_remainder_iff (Prune.Exact.plans (Cap.fields F) r d)
    (A.T.positive (fun _ ↦ M) q (height q)) (trials (fun _ ↦ M) q
      (Many.Exact.groups (fun _ ↦ M) q W r d) W d) lim
    (A.law.exact _ _ _ A.independent) (RandomBits.exact_training (Cap.stable F) r d)

variable (correct : Negligible A.error)
include ok pq pn pw load ready correct

theorem raw_counted {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Original.sharedClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Original.encryptionClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad)
    (r d : Nat) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    (L.experiment.Secure (RawClass Z q) ∧ ∀ X, RawClass Z q X →
      (L.runs X).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess X)) ↔
    ∀ X, RawClass Z q X → Tally.FiniteBalance q (records A J F
      (fun _ ↦ Data.unchanged) (fun z _ ↦ X z) r d) := by
  refine (raw_complete (V := V) (D := D) (Z := Z) A ok pq pn pw load ready correct
    hk se out base r d).trans ?_
  apply forall_congr'
  intro X
  apply forall_congr'
  rintro ⟨C,_,same⟩
  rw [← same]
  exact finite_iff A _ _ r d (fun z _ ↦ Actor.originals_limit q C z)

theorem flex_counted {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Tagged.sharedClass A.T
      (flex (catalog V pq pw ready) D A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Tagged.encryptionClass A.T
      (flex (catalog V pq pw ready) D A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad)
    (r d : Nat) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    (L.Secure (fun X ↦ FlexClass Z (Derived.actors X)) ∧ ∀ X, FlexClass Z (Derived.actors X) →
      (Derived.executions M q (height q) (Varying.positive q) A.K A.e A.enc A.decode X).Correct L.law ∧
      UniformSmall (L.excess X)) ↔
    ∀ X, FlexClass Z (Derived.actors X) → Tally.FiniteBalance q (records A J F
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Derived.actors X) r d) := by
  refine (flex_complete (V := V) (D := D) (Z := Z) A ok pq pn pw load ready correct
    hk se base r d).trans ?_
  apply forall_congr'
  intro X
  apply forall_congr'
  rintro ⟨C,_,same⟩
  rw [← same]
  exact finite_iff A _ _ r d (Actor.tagged_limit C)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Normalized
