module

public import Proofs.BeeKEM.Security.SelectLevelsRankedFamily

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

section

variable (C : RankGuide m q)
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexRanked : Paper.Menu P :=
  flexMenu (C.plans T.d) (C.code T.d) (Varying.positive q) S T.d T.player

noncomputable def rawRanked : Paper.Menu P :=
  rawMenu (C.plans A.d) (C.code A.d) (Varying.positive q) S A.d A.player

noncomputable def rankedRoot :=
  rawRoot (C.plans A.d) (C.code A.d) (Varying.positive q) S A.d A.player

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

namespace RankGuide

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : Sparse S)
include room sparse pm pq

theorem flex_miss :
    Residual.Close (flexMiss (C.plans T.d) (Varying.positive q) S T.d T.player)
      (fun z k ↦ flexEvent hh S T (C.pending T.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Ranked.error_le (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
    (C.rich_at T.d z j)
  have eq := flex_event_height (Varying.positive q) hh S (enough q) room (C.pending T.d) T z j
  simp only [magnitude,flexEvent]
  rw [← eq]
  exact bound

theorem raw_miss :
    Residual.Close (rawMiss (C.plans A.d) (Varying.positive q) S A.d A.player)
      (fun z k ↦ rawEvent hh S A (C.pending A.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Ranked.error_le (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    (C.rich_at A.d z j)
  have eq := raw_event_height (Varying.positive q) hh S (enough q) room (C.pending A.d) A z j
  simp only [magnitude,rawEvent]
  rw [← eq]
  exact bound

variable {hh S} (ok : S.Fast)
include ok

theorem flex_ranked
    (tests : Checks S q (flexRanked C S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (C.pending T.d) z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (C.flex_miss hh S T pm pq room sparse)
  exact flex_close pm pq (poly_height pq) (space q) ok ((C.count_poly pm pq).add (PolyBound.const 1))
    (C.cheap T.d pm pq) (C.deep T.d) T.fast T.before tests

theorem raw_ranked
    (tests : Checks S q (rawRanked C S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (rankedRoot C S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (C.pending A.d) z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (C.raw_miss hh S A pm pq room sparse)
  exact raw_close pm pq (poly_height pq) (space q) ok ((C.count_poly pm pq).add (PolyBound.const 1))
    (C.cheap A.d pm pq) (C.deep A.d) A.fast A.before tests extra

end RankGuide

end

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)
    (sparse : Sparse S)
include pm pq room ok sparse

section
variable {C : FlexCase P bits m q → RankGuide m q}
    (secure : Paper.Menu.Core S q reveal (fun T ↦ flexRanked (C T) S T))
include secure

theorem flex_ranked_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((C T).pending T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T ((C T).pending T.d)) fun T ↦
    (C T).flex_ranked T pm pq room sparse ok (Checks.of_core secure T)

include ph small in
theorem flex_ranked :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((C T).pending T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_ranked_test pm pq room ok sparse secure)

end

section
variable {C : RawCase P bits m q → RankGuide m q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦ rawRanked (C A) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (rankedRoot (C A) S A))
include secure extra

theorem raw_ranked_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((C A).pending A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A ((C A).pending A.d)) fun A ↦
    (C A).raw_ranked A pm pq room sparse ok (Checks.of_core secure A) (extra A)

include ph small in
theorem raw_ranked :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((C A).pending A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_ranked_test pm pq room ok sparse secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
