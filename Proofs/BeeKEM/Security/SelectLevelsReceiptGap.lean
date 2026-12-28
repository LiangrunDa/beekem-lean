module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptFamily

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

namespace Automatic

open Forecast (expanded longer upper)
open Cost (Tick)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (S : Setup P bits) (p : Masks m)

noncomputable def flexGap (B : WithTags P bits m q σ) (z : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal |diff (Receipt.flex (p z) (S.S z) (Varying.positive q z) (S.K z) (S.e z)
    (S.enc z) (S.decode z) (Receipt.select (fix B 0 z)))|

noncomputable def rawGap (q : Nat → Nat) (C : WithoutTags P bits m σ) (z : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal |diff (Receipt.raw (p z) (S.S z) (Varying.positive q z) (S.K z) (S.e z)
    (q z) ((fix C 0 z).player (q z+1)))|

def FlexAt (q : Nat → Nat) :=
  ∀ {σ : Nat → Type} (B : WithTags P bits m q σ), FlexCost B → Negligible (flexGap S p B)

def RawAt (q : Nat → Nat) :=
  ∀ {σ : Nat → Type} (C : WithoutTags P bits m σ), RawCost q C → Negligible (rawGap S p q C)

def FlexCheck (m q : Nat → Nat) := ∀ p : Masks m, FlexAt S p q
def RawCheck (m q : Nat → Nat) := ∀ p : Masks m, RawAt S p q

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}
    {B : WithTags P bits m q σ} {C : WithoutTags P bits m σ}

theorem flex_receive (ok : ∀ z ids, Instant.Strict (p z) (flexPlayer T 0 z ids)) (z : Nat) :
    flexGap S p (receiveTags T) z = flexKI S (Varying.positive q) T z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq,magnitude,totalFlex,one_tape,Residual.flexTotal,flexGap]
  have eq : Receipt.select (fix (receiveTags T) 0 z) =
      fun ids ↦ Receipt.convert (flexPlayer T 0 z ids) :=
    funext (Receipt.converted_code (fix T 0 z))
  rw [eq,Receipt.flex_convert _ _ _ _ _ _ _ _ (ok z)]

theorem flex_replay (B : WithTags P bits m q σ) (z : Nat) :
    flexGap S p B z = flexKI S (Varying.positive (expanded m q)) (tagged p B) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq,magnitude,totalFlex,one_tape,Residual.flexTotal,flexGap]
  have eq := Receipt.flex_lift (S.S z) (p z) (Varying.positive q z) (S.K z) (S.e z)
    (S.independent z) (Family.enough q z) (Varying.positive (expanded m q) z)
    (upper m q z) (S.enc z) (S.decode z) (fix B 0 z)
  exact congrArg (fun a ↦ ENNReal.ofReal |diff a|) eq

theorem raw_receive (ok : ∀ z, Instant.Strict (p z) (rawPlayer q A 0 z)) (z : Nat) :
    rawGap S p q (receivePlain q A) z = rawKI S (Varying.positive q) A q z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq,magnitude,totalRaw,one_tape,Residual.rawTotal,rawGap]
  have eq : (fix (receivePlain q A) 0 z).player (q z+1) =
      Receipt.convert (rawPlayer q A 0 z) := Receipt.code (fix A 0 z) _
  rw [eq,Receipt.raw_convert _ _ _ _ _ _ _ (ok z)]

theorem raw_replay (C : WithoutTags P bits m σ) (z : Nat) :
    rawGap S p q C z = rawKI S (Varying.positive (expanded m q)) (original p q C) (expanded m q) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq,magnitude,totalRaw,one_tape,Residual.rawTotal,rawGap]
  have eq := Receipt.raw_lift (S.S z) (p z) (Varying.positive q z) (S.K z) (S.e z)
    (S.independent z) (Family.enough q z) (Varying.positive (expanded m q) z)
    (upper m q z) (fix C 0 z)
  exact congrArg (fun a ↦ ENNReal.ofReal |diff a|) eq

end Automatic

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
