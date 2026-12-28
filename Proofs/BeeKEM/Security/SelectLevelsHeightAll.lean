module

public import Proofs.BeeKEM.Security.SelectLevelsHeightFamily
public import Proofs.BeeKEM.Security.VaryProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r H : Nat → Nat} (hh : ∀ z, 0 < h z) (hH : ∀ z, 0 < H z)
    (S : Setup P bits) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (upper : ∀ z, Nat.clog 2 (q z+2) ≤ H z)

include room upper

theorem flex_test_height : Target.FlexTest hh S m q ↔ Target.FlexTest hH S m q := by
  unfold Target.FlexTest
  simp only [flex_ki_height hh hH S room upper]

theorem raw_test_height : Target.RawTest hh S m q ↔ Target.RawTest hH S m q := by
  unfold Target.RawTest
  simp only [raw_ki_height hh hH S room upper]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (small : Negligible S.honestError)

include pm pq ph small

theorem flex_of_height (T : Tagged P bits m q σ r)
    (ki : UniformSmall (flexKI S hH T)) : FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← flex_ki_height hh hH S room upper] at ki
  have rel := flex_reliable S hh T pm pq ph room small
  exact ⟨ki,rel,Phase.Private.flex_score S hh T ki rel⟩

theorem raw_of_height (A : Phase.Private.Original P bits m σ r)
    (ki : UniformSmall (rawKI S hH A q)) : RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← raw_ki_height hh hH S room upper] at ki
  have rel := raw_reliable S hh A pm pq ph room small
  exact ⟨ki,rel,Phase.Private.raw_score S hh A ki rel⟩

variable (pH : PolyBound H)
include pH

theorem flex_all_height : FlexAll hh S m q ↔ FlexAll hH S m q :=
  ⟨fun a _ pr _ T fast ↦ flex_of_height hH hh S upper room pm pq pH small T (a pr T fast).1,
   fun a _ pr _ T fast ↦ flex_of_height hh hH S room upper pm pq ph small T (a pr T fast).1⟩

theorem raw_all_height : RawAll hh S m q ↔ RawAll hH S m q :=
  ⟨fun a _ pr _ A fast ↦ raw_of_height hH hh S upper room pm pq pH small A (a pr A fast).1,
   fun a _ pr _ A fast ↦ raw_of_height hh hH S room upper pm pq ph small A (a pr A fast).1⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
