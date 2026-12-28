module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedThin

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

variable (pm : PolyBound m) (pq : PolyBound q) (s : Schedule q)

theorem flex_weight (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (u : Spot.Test m q)
    (z : Nat) (p : Transcript (User (m z)) → Prop) (pos : ∀ t, p t → t.guess = true) :
    (flexLaw hh S (selectFlex pq s u T) z (s.win z)).value p =
      (flexLaw hh S T z (s.win z)).value
        (fun t ↦ p t ∧ (u.run z (s.win z) t).value = true) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flexLaw,selectFlex,FinalTests.flex_player]
  exact EndFilter.weight (q := q z) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (s.win z) (flexPlayer T.player 0 z) (S.S z) (u.run z (s.win z)) pos

theorem flex_thin (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) (b : Nat) :
    let X := selectFlex pq s (thinTest pm pq (flexLaw hh S T) T.d b) T
    FlexOnly s (eligibleTest pm pq X.d) X ∧ Spread s b X.d (flexLaw hh S X) :=
  ⟨flex_only pq s T (fun z ↦ thin_on pm pq _ _ _ z (s.win z)),
    spread pm pq s _ _ _ (flex_weight pq s hh S T _)⟩

theorem raw_weight (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (u : Spot.Test m q)
    (z : Nat) (p : Transcript (User (m z)) → Prop) (pos : ∀ t, p t → t.guess = true) :
    (rawLaw hh S (selectRaw pq s u A) z (s.win z)).value p =
      (rawLaw hh S A z (s.win z)).value
        (fun t ↦ p t ∧ (u.run z (s.win z) t).value = true) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [rawLaw,selectRaw,FinalTests.raw_player]
  exact EndFilter.weight (q := q z) (hh z) (S.K z) (S.e z) Data.unchanged
    (s.win z) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (u.run z (s.win z)) pos

theorem raw_thin (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) (b : Nat) :
    let X := selectRaw pq s (thinTest pm pq (rawLaw hh S A) A.d b) A
    RawOnly s (eligibleTest pm pq X.d) X ∧ Spread s b X.d (rawLaw hh S X) :=
  ⟨raw_only pq s A (fun z ↦ thin_on pm pq _ _ _ z (s.win z)),
    spread pm pq s _ _ _ (raw_weight pq s hh S A _)⟩

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
