module

public import Proofs.BeeKEM.Security.SelectLevelsInstantFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Immediate

open Forecast (expanded longer)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def FlexCheck (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ {σ : Nat → Type} (T : Tagged P bits m q σ (fun _ ↦ 0)), FlexFast T → FlexFixed T →
    Negligible (fun z ↦ flexKI S (Varying.positive q) T z 1)

def RawCheck (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ (fun _ ↦ 0)), RawFast q A → RawFixed q A →
    Negligible (fun z ↦ rawKI S (Varying.positive q) A q z 1)

variable {α : Nat → Type} [∀ z, Reserve.Policy (User (m z)) (α z)]
    {T : Tagged P bits m q σ (fun _ ↦ 0)} {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

    {S : Setup P bits} {τ : Nat → Type} (pm : PolyBound m) (pq : PolyBound q)
    (w : Schedule q) (d : ∀ z, α z) (F : Tests m)

theorem flex_same (B : Tagged P bits m (expanded m q) τ (fun _ ↦ 0))
    (eq : ∀ z, flexPlayer B 0 z = fun ids ↦ Instant.regular (S.fill z) (d z) (w.win z) (F z)
      (flexPlayer T 0 z (ids ∘ Collect.slot (longer m q z)))) (z : Nat) :
    totalFlex (Varying.positive (expanded m q)) S (tagged S.fill w d F T) z 1 =
      totalFlex (Varying.positive (expanded m q)) S B z 1 := by
  rw [totalFlex,one_tape,Residual.flexTotal,totalFlex,one_tape,Residual.flexTotal,flex_player,eq]
  exact congrArg diff (Instant.flex_rate _ _ _ _ _ _ _ _ _ _
    (fun ids ↦ flexPlayer T 0 z (ids ∘ Collect.slot (longer m q z))))

theorem raw_same (B : Phase.Private.Original P bits m τ (fun _ ↦ 0))
    (eq : ∀ z, rawPlayer (expanded m q) B 0 z = Instant.regular (S.fill z) (d z) (w.win z) (F z)
      (rawPlayer q A 0 z)) (z : Nat) :
    totalRaw m (expanded m q) (height (expanded m q)) (Varying.positive (expanded m q)) S (original S.fill w d F A) z 1 =
      totalRaw m (expanded m q) (height (expanded m q)) (Varying.positive (expanded m q)) S B z 1 := by
  rw [totalRaw,one_tape,Residual.rawTotal,totalRaw,one_tape,Residual.rawTotal,raw_player,eq]
  exact congrArg diff (Instant.raw_rate (Q := expanded m q z) _ _ _ _ _ _ _ _ (rawPlayer q A 0 z))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include pm pq

theorem flex_apply (one : FlexCheck S m (expanded m q)) (fast : FlexFast T) (paid : Paid q F)
    (B : Tagged P bits m (expanded m q) τ (fun _ ↦ 0))
    (eq : ∀ z, flexPlayer B 0 z = fun ids ↦ Instant.regular (S.fill z) (d z) (w.win z) (F z)
      (flexPlayer T 0 z (ids ∘ Collect.slot (longer m q z)))) :
    Negligible (fun z ↦ magnitude (totalFlex (Varying.positive (expanded m q)) S B) z 1) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  have tiny := one _ (flex_fast S.fill w d F pm pq paid fast) (flex_fixed S.fill w d F)
  simpa only [Phase.Private.flex_eq,magnitude,flex_same w d F (T := T) B eq] using tiny

theorem raw_apply (one : RawCheck S m (expanded m q)) (fast : RawFast q A) (paid : Paid q F)
    (B : Phase.Private.Original P bits m τ (fun _ ↦ 0))
    (eq : ∀ z, rawPlayer (expanded m q) B 0 z = Instant.regular (S.fill z) (d z) (w.win z) (F z)
      (rawPlayer q A 0 z)) :
    Negligible (fun z ↦ magnitude (totalRaw m (expanded m q) (height (expanded m q)) (Varying.positive (expanded m q)) S B) z 1) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  have tiny := one _ (raw_fast S.fill w d F pm pq paid fast) (raw_fixed S.fill w d F)
  simpa only [Phase.Private.raw_eq,magnitude,raw_same w d F (A := A) B eq] using tiny

end Immediate

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
