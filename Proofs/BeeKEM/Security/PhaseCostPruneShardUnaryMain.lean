module

public import Proofs.BeeKEM.Security.PhaseCostPruneShardUnary
public import Proofs.BeeKEM.Security.PhaseCostPruneUnaryMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Unary

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

open Joint (Pair)
open Oracle.RandomBits (SameTraining)
open Residual (Amount magnitude)

open MeasureTheory Oracle
open Grouped.Meter (Schedules Timely)
open Lottery (RawPolicy FlexPolicy)
open FixedCoins (raw flex)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N L W : Nat → Nat}
    {J : Cuts q N} {D : Schedules J} {hh : ∀ z, 0 < h z} {R : Rules bits m q N L W}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def Covered (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (R : Rules bits m q N L W) : Prop :=
  ∃ r err, UniformSmall (magnitude err) ∧ Supported J hh K e S f A R r err

theorem covered {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {r : Nat}
    (h : Full J hh K e f A R r) : Covered J hh K e S f A R :=
  ⟨r,_,Teach.no_exceptions,h.supported⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Sampling.Setup P bits) (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (correct : Negligible A.error) (load : Timely D) (V : Meter.Programs R)
    (pL : PolyBound L) (pW : PolyBound W) (fast : Meter.Ready V)

include ok pm pq ph pn room correct load

local notation "alg" => directory V pm pq pL pW fast

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw alg D A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw alg D A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw alg D A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (train : Covered J hh A.K A.e A.S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z) R) :
    UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Growth.rawExcess m q h hh A.K A.e A.S (originals q X)) := by
  obtain ⟨_,_,rare,train⟩ := train
  exact Sampling.Unary.raw_main (U := alg) (D := D) (hh := hh) A ok pm pq ph pn room correct load
    (sameTraining V pm pq pL pW fast) hk se out base actor
    (adequate V pm pq pL pW fast (fun z _ ↦ Actor.originals_limit q X z) rare train)

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex alg D A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex alg D A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (train : Covered J hh A.K A.e A.S
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X) R) :
    UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) := by
  obtain ⟨_,_,rare,train⟩ := train
  exact Sampling.Unary.flex_main (U := alg) (D := D) (hh := hh) A ok pm pq ph pn room correct load
    (sameTraining V pm pq pL pW fast) hk se base actor
    (adequate V pm pq pL pW fast (Actor.tagged_limit X) rare train)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Unary
