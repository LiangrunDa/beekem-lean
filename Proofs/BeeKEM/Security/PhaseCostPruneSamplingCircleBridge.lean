module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleVolume

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle

open IdealSecret Wide Wide.Select MeasureTheory Oracle
open Varying (height)
open Polar.Stagger.Roster (schedule)
open Lottery.Audit (RawClass FlexClass)
open Wide.Select.Meter (Actor)

variable {P : Nat → Suite} {m bits n r d q : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (A : Setup P bits) (pm : PolyBound m) (pq : PolyBound q)

noncomputable abbrev rawTests :=
  FixedCoins.raw (software bits pm pq) (schedule q) A.T A.S A.e (height q)
    (Roster.rawPolicy A m)

noncomputable abbrev flexTests :=
  FixedCoins.flex (software bits pm pq) (schedule q) A.T A.S A.e (height q)
    (Roster.flexPolicy A m q) A.enc

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (ok : A.Fast) (correct : Negligible A.error)
include ok correct

theorem raw_of_cover {B : Nat} {X : Actors P bits m}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawTests A pm pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawTests A pm pq)))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (rawTests A pm pq)))
    (actor : RawClass (Roster.rawPolicy A m) q X)
    (covered : Cover (q := q) (B+2) (Varying.positive q) A.K A.e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ X z)) :
    UniformSmall (Wide.advantage m q (height q) (Varying.positive q) A.K A.e A.S X) ∧
      Wide.Reliable m q (height q) (Varying.positive q) A.K A.e A.S X ∧
      UniformSmall (Growth.rawExcess m q (height q) (Varying.positive q) A.K A.e A.S X) := by
  obtain ⟨C,legal,rfl⟩ := actor
  exact Sampling.Unary.raw_main (U := software bits pm pq) (D := schedule q)
    (hh := Varying.positive q) (Z := Roster.rawPolicy A m) A ok pm pq (Varying.poly_height pq)
    (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _) correct
    (Grouped.Meter.whole_timely q) (stable pm pq) hk se out
    ⟨rfl,rfl,rfl⟩ legal (covered.adequate pm pq)

theorem flex_of_cover {B : Nat} {X : Derived.Actors P bits m q}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexTests A pm pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexTests A pm pq)))
    (actor : FlexClass (Roster.flexPolicy A m q) X)
    (covered : Cover (q := q) (B+2) (Varying.positive q) A.K A.e
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) X) :
    UniformSmall (Derived.advantage m q (height q) (Varying.positive q) A.K A.e A.S X A.enc A.decode) ∧
      Derived.Reliable m q (height q) (Varying.positive q) A.K A.e A.S X A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q (height q) (Varying.positive q) A.K A.e A.S X A.enc A.decode) := by
  obtain ⟨C,legal,rfl⟩ := actor
  exact Sampling.Unary.flex_main (U := software bits pm pq) (D := schedule q)
    (hh := Varying.positive q) (Z := Roster.flexPolicy A m q) A ok pm pq (Varying.poly_height pq)
    (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _) correct
    (Grouped.Meter.whole_timely q) (stable pm pq) hk se
    ⟨rfl,rfl,rfl⟩ legal (covered.adequate pm pq)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
