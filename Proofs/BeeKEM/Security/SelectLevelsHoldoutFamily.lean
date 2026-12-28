module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutGame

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

def FlexHoldout (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (T : FlexCase P bits m q) (a b : Nat) :=
  ∀ z, Replay.holdoutCheck (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (s.win z) (flexPlayer T.player 0 z) (S.S z) (height q z)
    (T.d z).2.2.1 (Attention.eligible T.d z (s.win z)) z a b

theorem flex_holdout {s : Schedule q} {T : FlexCase P bits m q}
    (rel : RelativeAt s T.d (flexLaw hh S T) a ((b+2)*2)) : FlexHoldout hh S s T a b := by
  intro z
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.holdoutCheck_of_relative (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (s.win z) (flexPlayer T.player 0 z) (S.S z) (height q z)
    (T.d z).2.2.1 (Attention.eligible T.d z (s.win z)) (rel z)

def FlexValidation (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat), ∃ b : Nat, ∀ T : FlexCase P bits m q,
    T.d = d → FlexOnly s (eligibleTest pm pq d) T →
    FlexHoldout hh S s T a b → Precise s a (flexKI S hh T.player)

theorem flex_holdout_relative (good : FlexValidation pm pq hh S) : FlexRelative pm pq hh S := by
  intro d s a
  obtain ⟨b,pass⟩ := good d s a
  refine ⟨(b+2)*2,fun T eq stay rel ↦ ?_⟩
  subst d
  exact pass T rfl stay (flex_holdout rel)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_validation_necessary (secure : Target.FlexTest hh S m q) : FlexValidation pm pq hh S :=
  fun _ s a ↦ ⟨0,fun T _ _ _ ↦
    (secure T.d T.player T.fast T.before).schedule s.win s.pos a⟩

def RawHoldout (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (A : RawCase P bits m q) (a b : Nat) :=
  ∀ z, Replay.holdoutCheck (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (s.win z) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (height q z)
    (A.d z).2.2.1 (Attention.eligible A.d z (s.win z)) z a b

theorem raw_holdout {s : Schedule q} {A : RawCase P bits m q}
    (rel : RelativeAt s A.d (rawLaw hh S A) a ((b+2)*2)) : RawHoldout hh S s A a b := by
  intro z
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.holdoutCheck_of_relative (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (s.win z) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (height q z)
    (A.d z).2.2.1 (Attention.eligible A.d z (s.win z)) (rel z)

def RawValidation (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat), ∃ b : Nat, ∀ A : RawCase P bits m q,
    A.d = d → RawOnly s (eligibleTest pm pq d) A →
    RawHoldout hh S s A a b → Precise s a (rawKI S hh A.player q)

theorem raw_holdout_relative (good : RawValidation pm pq hh S) : RawRelative pm pq hh S := by
  intro d s a
  obtain ⟨b,pass⟩ := good d s a
  refine ⟨(b+2)*2,fun A eq stay rel ↦ ?_⟩
  subst d
  exact pass A rfl stay (raw_holdout rel)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_validation_necessary (secure : Target.RawTest hh S m q) : RawValidation pm pq hh S :=
  fun _ s a ↦ ⟨0,fun A _ _ _ ↦
    (secure A.d A.player A.fast A.before).schedule s.win s.pos a⟩

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
