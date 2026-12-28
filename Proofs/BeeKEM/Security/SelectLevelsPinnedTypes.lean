module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedPrecision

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

def FlexLate (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (s : Schedule q) (T : FlexCase P bits m q),
    FlexOnly s (overdueTest pm pq T.d) T →
    Negligible (fun z ↦ flexKI S hh T.player z (s.win z))

def FlexThin (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat), ∃ b : Nat, ∀ T : FlexCase P bits m q,
    T.d = d → FlexOnly s (eligibleTest pm pq d) T →
    Spread s b d (flexLaw hh S T) → Precise s a (flexKI S hh T.player)

theorem flex_necessary (secure : Target.FlexTest hh S m q) :
    FlexLate pm pq hh S ∧ FlexThin pm pq hh S := by
  constructor
  · exact fun s T _ ↦ (secure T.d T.player T.fast T.before).schedule s.win s.pos
  intro d s a
  exact ⟨0,fun T _ _ _ ↦ (secure T.d T.player T.fast T.before).schedule s.win s.pos a⟩

theorem flex_rate (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (s : Schedule q) (u : Spot.Test m q) (T : FlexCase P bits m q) (z : Nat) :
    flexKI S hh (selectFlex pq s u T).player z (s.win z) =
    magnitude (flexEvent hh S T (FinalTests.event u)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  simp only [magnitude,selectFlex,FinalTests.flex_total]

def RawLate (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (s : Schedule q) (A : RawCase P bits m q),
    RawOnly s (overdueTest pm pq A.d) A →
    Negligible (fun z ↦ rawKI S hh A.player q z (s.win z))

def RawThin (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat), ∃ b : Nat, ∀ A : RawCase P bits m q,
    A.d = d → RawOnly s (eligibleTest pm pq d) A →
    Spread s b d (rawLaw hh S A) → Precise s a (rawKI S hh A.player q)

theorem raw_necessary (secure : Target.RawTest hh S m q) :
    RawLate pm pq hh S ∧ RawThin pm pq hh S := by
  constructor
  · exact fun s A _ ↦ (secure A.d A.player A.fast A.before).schedule s.win s.pos
  intro d s a
  exact ⟨0,fun A _ _ _ ↦ (secure A.d A.player A.fast A.before).schedule s.win s.pos a⟩

theorem raw_rate (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (s : Schedule q) (u : Spot.Test m q) (A : RawCase P bits m q) (z : Nat) :
    rawKI S hh (selectRaw pq s u A).player q z (s.win z) =
    magnitude (rawEvent hh S A (FinalTests.event u)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  simp only [magnitude,selectRaw,FinalTests.raw_total]

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
