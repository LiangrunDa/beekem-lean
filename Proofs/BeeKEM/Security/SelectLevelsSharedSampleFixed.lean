module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleScreen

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)

variable (s : Schedule q)

theorem flex_fixed (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (stay : FlexOnly s u T) (z : Nat) :
    flexKI S hh T.player z (s.win z) =
      magnitude (flexEvent hh S T (FinalTests.event u)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  have eq := FinalTests.flex_total hh S T u s.win z
  simp only [totalFlex,one_tape,Residual.flexTotal,FinalTests.flex_player,stay z 0] at eq
  exact congrArg (fun r : ℝ ↦ ENNReal.ofReal |r|) (show
    totalFlex hh S T.player z (s.win z) = flexEvent hh S T (FinalTests.event u) z (s.win z) from by
      simpa only [totalFlex,one_tape,Residual.flexTotal] using eq)

theorem flex_screened (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (stay : FlexOnly s u T) (a z : Nat)
    (big : SharedSample.Above z a (massAt s T.d (flexLaw hh S T) z)) :
    flexKI S hh
      (selectFlex pq s (screen s T.d (flexLaw hh S T) a u) T).player z (s.win z) =
      flexKI S hh T.player z (s.win z) := by
  rw [flex_rate,flex_fixed s hh S T stay]
  unfold magnitude flexEvent
  rw [screen_event _ _ _ _ _ _ big]

theorem raw_fixed (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (stay : RawOnly s u A) (z : Nat) :
    rawKI S hh A.player q z (s.win z) =
      magnitude (rawEvent hh S A (FinalTests.event u)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  have eq := FinalTests.raw_total hh S A u s.win z
  simp only [totalRaw,one_tape,Residual.rawTotal,FinalTests.raw_player,stay z 0] at eq
  exact congrArg (fun r : ℝ ↦ ENNReal.ofReal |r|) (show
    totalRaw m q h hh S A.player z (s.win z) = rawEvent hh S A (FinalTests.event u) z (s.win z) from by
      simpa only [totalRaw,one_tape,Residual.rawTotal] using eq)

theorem raw_screened (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (stay : RawOnly s u A) (a z : Nat)
    (big : SharedSample.Above z a (massAt s A.d (rawLaw hh S A) z)) :
    rawKI S hh
      (selectRaw pq s (screen s A.d (rawLaw hh S A) a u) A).player q z (s.win z) =
      rawKI S hh A.player q z (s.win z) := by
  rw [raw_rate,raw_fixed s hh S A stay]
  unfold magnitude rawEvent
  rw [screen_event _ _ _ _ _ _ big]

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
