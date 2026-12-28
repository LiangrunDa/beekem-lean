module

public import Proofs.BeeKEM.Security.SelectLevelsLocalCellsCase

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

variable {s : Schedule q} {C : References m q} {G : Grouping m q}

theorem flex_trial_precise
    (check : FlexTrial pm pq hh S s d C G (a+1) b)
    (j : Choice G) (T : FlexCase P bits m q) (eq : T.d = d) (only : FlexOnly s (region pm pq d C G j) T)
    (low : Spread s (a+1+(b+2)*2+2) d (flexLaw hh S T)) :
    Precise s a (flexKI S hh T.player) := by
  subst d
  let W := flexLaw hh S T
  let u := eligibleTest pm pq T.d
  let F := screen s T.d W (a+1) u
  let X := selectFlex pq s F T
  have stay := flex_region pm pq T j only
  have same : FlexOnly s (region pm pq T.d C G j) X := flex_preserve pq T only F
  have read : RealIff q (FinalTests.event u) (Attention.eligible T.d) :=
    FinalTests.eligible_iff pm pq T.d
  have rel : RelativeAt s T.d (flexLaw hh S X) (a+1) ((b+2)*2) :=
    relative_at s T.d W (a+1) ((b+2)*2) low (flex_weight pq s hh S T F) read
  exact precise_of_above s a (m := massAt s T.d W)
    (read.flex_journal (hh := hh) T)
    (fun z ↦ (flex_dominated hh S T z (s.win z)).2 _)
    (flex_fixed s hh S T stay) (flex_screened pq s hh S T stay (a+1))
    (check j X rfl same (flex_holdout rel))

theorem raw_trial_precise
    (check : RawTrial pm pq hh S s d C G (a+1) b)
    (j : Choice G) (A : RawCase P bits m q) (eq : A.d = d) (only : RawOnly s (region pm pq d C G j) A)
    (low : Spread s (a+1+(b+2)*2+2) d (rawLaw hh S A)) :
    Precise s a (rawKI S hh A.player q) := by
  subst d
  let W := rawLaw hh S A
  let u := eligibleTest pm pq A.d
  let F := screen s A.d W (a+1) u
  let X := selectRaw pq s F A
  have stay := raw_region pm pq A j only
  have same : RawOnly s (region pm pq A.d C G j) X := raw_preserve pq A only F
  have read : RealIff q (FinalTests.event u) (Attention.eligible A.d) :=
    FinalTests.eligible_iff pm pq A.d
  have rel : RelativeAt s A.d (rawLaw hh S X) (a+1) ((b+2)*2) :=
    relative_at s A.d W (a+1) ((b+2)*2) low (raw_weight pq s hh S A F) read
  exact precise_of_above s a (m := massAt s A.d W)
    (read.raw_journal (hh := hh) A)
    (fun z ↦ (raw_dominated hh S A z (s.win z)).2 _)
    (raw_fixed s hh S A stay) (raw_screened pq s hh S A stay (a+1))
    (check j X rfl same (raw_holdout rel))

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
