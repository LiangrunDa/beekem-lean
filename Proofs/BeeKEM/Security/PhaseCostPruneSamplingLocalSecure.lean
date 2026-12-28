module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalActors

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select MeasureTheory Oracle
open Varying (height)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Polar.Stagger.Roster (schedule)
open Wide.Select.Meter (Actor)

variable {P : Nat → Suite} {bits m q u : Nat → Nat} {σ : Nat → Type}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (A : Setup P bits) (pm : PolyBound m) (pq : PolyBound q)

noncomputable abbrev rawTests (Z : RawPolicy P bits m σ) :=
  FixedCoins.raw (directory bits pm pq) (schedule q) A.T A.S A.e (height q) Z

noncomputable abbrev flexTests (Z : FlexPolicy P bits m q σ) :=
  FixedCoins.flex (directory bits pm pq) (schedule q) A.T A.S A.e (height q) Z A.enc

local notation "H" => height q
local notation "posH" => Varying.positive q

abbrev RawResult (A : Setup P bits) (q : Nat → Nat) (X : Actors P bits m) : Prop :=
  UniformSmall (Wide.advantage m q (height q) (Varying.positive q) A.K A.e A.S X) ∧
    Wide.Reliable m q (height q) (Varying.positive q) A.K A.e A.S X ∧
    UniformSmall (Growth.rawExcess m q (height q) (Varying.positive q) A.K A.e A.S X)

abbrev FlexResult (X : Derived.Actors P bits m q) : Prop :=
  UniformSmall (Derived.advantage m q H posH A.K A.e A.S X A.enc A.decode) ∧
    Derived.Reliable m q H posH A.K A.e A.S X A.enc A.decode ∧
    UniformSmall (Growth.flexExcess m q H posH A.K A.e A.S X A.enc A.decode)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (ok : A.Fast) (correct : Negligible A.error)
include ok correct

theorem raw_of_split {Z : RawPolicy P bits m σ} {X : Actors P bits m}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawTests A pm pq Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawTests A pm pq Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (rawTests A pm pq Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawClass Z q X)
    (good : Split (q := q) posH A.K A.e (fun _ ↦ Data.unchanged) (fun z _ ↦ X z)) :
    RawResult A q X := by
  obtain ⟨C,allowed,rfl⟩ := actor
  exact Shard.Unary.raw_main (D := schedule q) (hh := posH) (Z := Z) A ok pm pq
    (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _) correct
    (Grouped.Meter.whole_timely q) (programs bits m q (fun _ ↦ 1))
    (classes_poly pm) (fields_poly pm pq) (ready _ _ _ pq) hk se out base allowed
    (good.covered (fun z _ ↦ Actor.originals_limit q C z))

theorem flex_of_split {Z : FlexPolicy P bits m q σ} {X : Derived.Actors P bits m q}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexTests A pm pq Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexTests A pm pq Z)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexClass Z X)
    (good : Split posH A.K A.e (fun z ↦ Derived.transform (A.enc z) (A.decode z)) X) :
    FlexResult A X := by
  obtain ⟨C,allowed,rfl⟩ := actor
  exact Shard.Unary.flex_main (D := schedule q) (hh := posH) (Z := Z) A ok pm pq
    (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _) correct
    (Grouped.Meter.whole_timely q) (programs bits m q (fun _ ↦ 1))
    (classes_poly pm) (fields_poly pm pq) (ready _ _ _ pq) hk se base allowed
    (good.covered (Actor.tagged_limit C))

theorem raw_main (C : Actor.Original P bits m σ)
    (cost : Actor.RawPrice q u C) (pu : PolyBound u)
    (pass : Approved (q := q) (fun z _ ↦ Actor.originals q C z))
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawTests A pm pq (rawPolicy A m q σ)))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawTests A pm pq (rawPolicy A m q σ))))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (rawTests A pm pq (rawPolicy A m q σ)))) :
    RawResult A q (Actor.originals q C) := by
  have actor : RawClass (rawPolicy A m q σ) q (Actor.originals q C) :=
    ⟨C,⟨pass,u,pu,cost⟩,rfl⟩
  exact raw_of_split A pm pq ok correct hk se out ⟨rfl,rfl,rfl⟩ actor (raw_approved actor)

theorem flex_main (C : Actor.DerivedCode P bits m q σ)
    (cost : Actor.FlexPrice u C) (pu : PolyBound u) (pass : Approved (Actor.tagged C))
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexTests A pm pq (flexPolicy A m q σ)))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexTests A pm pq (flexPolicy A m q σ)))) :
    FlexResult A (Actor.tagged C) := by
  have actor : FlexClass (flexPolicy A m q σ) (Actor.tagged C) := ⟨C,⟨pass,u,pu,cost⟩,rfl⟩
  exact flex_of_split A pm pq ok correct hk se ⟨rfl,rfl,rfl⟩ actor (flex_approved actor)

theorem raw_roster {C : Polar.Stagger.Raw P bits m}
    (pu : PolyBound u) (fits : Polar.Stagger.RawFits C q u)
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawTests A pm pq (Roster.rawPolicy A m)))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawTests A pm pq (Roster.rawPolicy A m))))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (rawTests A pm pq (Roster.rawPolicy A m)))) :
    RawResult A q (Polar.Stagger.rawPlayer C) :=
  let actor := Roster.raw_class A pq pu fits
  raw_of_split A pm pq ok correct hk se out ⟨rfl,rfl,rfl⟩ actor (raw_dispatch actor)

theorem flex_roster {C : Polar.Stagger.Flex P bits m q}
    (pu : PolyBound u) (fits : Polar.Stagger.FlexFits C u)
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexTests A pm pq (Roster.flexPolicy A m q)))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexTests A pm pq (Roster.flexPolicy A m q)))) :
    FlexResult A (Polar.Stagger.flexPlayer C) :=
  let actor := Roster.flex_class A pq pu fits
  flex_of_split A pm pq ok correct hk se ⟨rfl,rfl,rfl⟩ actor (flex_dispatch actor)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
