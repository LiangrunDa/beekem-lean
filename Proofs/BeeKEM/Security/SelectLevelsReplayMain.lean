module

public import Proofs.BeeKEM.Security.SelectLevelsReplayClose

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)
include pm pq room ok

section
variable {pick : FlexCase P bits m q → ReplayMenu m q}
    (secure : Paper.Menu.Core S q reveal (fun T ↦ flexReplay (pick T) S T))
include secure

theorem flex_replay_test (acc : ∀ T, (pick T).Accurate T.d S) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((pick T).refusal T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T ((pick T).refusal T.d)) fun T ↦
    flex_replay_close (pick T) T room pm pq ok (acc T) (Checks.of_core secure T)

include ph small

theorem flex_replay (acc : ∀ T, (pick T).Accurate T.d S) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((pick T).refusal T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_replay_test pm pq room ok secure acc)

theorem flex_replay_sparse (sparse : Sparse S) (has : ∀ T, (pick T).Separate) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((pick T).refusal T.d)) :=
  flex_replay pm pq ph room ok small secure
    (fun T ↦ (pick T).accurate_of_sparse T.d S pm pq sparse (has T))

end

section
variable {pick : RawCase P bits m q → ReplayMenu m q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦ rawReplay (pick A) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (replayRoot (pick A) S A))
include secure extra

theorem raw_replay_test (acc : ∀ A, (pick A).Accurate A.d S) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((pick A).refusal A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A ((pick A).refusal A.d)) fun A ↦
    raw_replay_close (pick A) A room pm pq ok (acc A) (Checks.of_core secure A) (extra A)

include ph small

theorem raw_replay (acc : ∀ A, (pick A).Accurate A.d S) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((pick A).refusal A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_replay_test pm pq room ok secure extra acc)

theorem raw_replay_sparse (sparse : Sparse S) (has : ∀ A, (pick A).Separate) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((pick A).refusal A.d)) :=
  raw_replay pm pq ph room ok small secure extra
    (fun A ↦ (pick A).accurate_of_sparse A.d S pm pq sparse (has A))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
