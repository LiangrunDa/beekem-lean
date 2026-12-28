module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelativePrecision

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

namespace Relative

open Pinned (Schedule Precise selectFlex selectRaw FlexOnly RawOnly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexCheck (pm : PolyBound m) (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Pinned.Schedule q) (a : Nat), ∃ b : Nat,
    ∀ T : FlexCase P bits m q, T.d = d → FlexOnly s (basis pm pq d) T →
      Spread a b d s (flexLaw hh S T) → Precise s a (flexKI S hh T.player)

def RawCheck (pm : PolyBound m) (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Pinned.Schedule q) (a : Nat), ∃ b : Nat,
    ∀ A : RawCase P bits m q, A.d = d → RawOnly s (basis pm pq d) A →
      Spread a b d s (rawLaw hh S A) → Precise s a (rawKI S hh A.player q)

theorem flex_necessary (yes : Target.FlexTest hh S m q) : FlexCheck pm pq hh S := by
  intro d s a
  exact ⟨0,fun T _ _ _ ↦ (yes T.d T.player T.fast T.before).schedule s.win s.pos a⟩

theorem raw_necessary (yes : Target.RawTest hh S m q) : RawCheck pm pq hh S := by
  intro d s a
  exact ⟨0,fun A _ _ _ ↦ (yes A.d A.player A.fast A.before).schedule s.win s.pos a⟩

variable (s : Pinned.Schedule q) (a b : Nat)

theorem flex_spread (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) :
    let X := selectFlex pq s (screen a b (flexLaw hh S T) T.d pm pq) T
    FlexOnly s (basis pm pq T.d) X ∧ Spread a b T.d s (flexLaw hh S X) :=
  ⟨Pinned.flex_only pq s T (fun z ↦ screen_on a b _ _ pm pq z (s.win z)),
    spread a b _ _ pm pq s _ (Pinned.flex_weight pq s hh S T _)⟩

theorem raw_spread (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) :
    let X := selectRaw pq s (screen a b (rawLaw hh S A) A.d pm pq) A
    RawOnly s (basis pm pq A.d) X ∧ Spread a b A.d s (rawLaw hh S X) :=
  ⟨Pinned.raw_only pq s A (fun z ↦ screen_on a b _ _ pm pq z (s.win z)),
    spread a b _ _ pm pq s _ (Pinned.raw_weight pq s hh S A _)⟩

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
