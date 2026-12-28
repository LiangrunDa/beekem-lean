module

public import Proofs.BeeKEM.Security.SelectLevelsSpotPlans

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

open Registration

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

variable (C : References m q) (u : Spot.Test m q)

section
variable (T : FlexCase P bits m q)

noncomputable def flexSpot (pq : PolyBound q) (C : References m q) (u : Spot.Test m q)
    (S : Setup P bits) (T : FlexCase P bits m q) (b : Bool) :=
  flexMenu (Spot.plans pq C u T.d b) (Spot.code pq C u T.d b)
    (Varying.positive q) S T.d T.player

theorem flex_spot_close (sparse : ActiveSparse S) (b : Bool)
    (tests : Checks S q (flexSpot pq C u S T b)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (Spot.rest T.d C u b) z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans (flex_close pm pq (poly_height pq) (space q) ok
    (((EditBudget.fixed pq 0).count_poly C pm pq).add (PolyBound.const 1))
    (Spot.cheap pq C u T.d b pm) (Spot.deep pq C u T.d b) T.fast T.before tests) ?_
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := sparse.repeats pm pq (poly_height pq)
  refine (rare.add rare).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Nearby.switch_error (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (T.d z).2.2.1
    (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
    ((EditBudget.fixed pq 0).rich_at C Attention.noEdit z j) (u.run z j)
    b (Spot.rest T.d C u b z j) (Spot.rest_iff T.d C u b z j)
  simp only [magnitude,flexEvent]
  rw [← flex_event_height (Varying.positive q) hh S (enough q) room (Spot.rest T.d C u b) T z j]
  exact bound

end

section
variable (A : RawCase P bits m q)

noncomputable def rawSpot (pq : PolyBound q) (C : References m q) (u : Spot.Test m q)
    (S : Setup P bits) (A : RawCase P bits m q) (b : Bool) :=
  rawMenu (Spot.plans pq C u A.d b) (Spot.code pq C u A.d b)
    (Varying.positive q) S A.d A.player

noncomputable def spotRoot (pq : PolyBound q) (C : References m q) (u : Spot.Test m q)
    (S : Setup P bits) (A : RawCase P bits m q) (b : Bool) :=
  rawRoot (Spot.plans pq C u A.d b) (Spot.code pq C u A.d b)
    (Varying.positive q) S A.d A.player

theorem raw_spot_close (sparse : ActiveSparse S) (b : Bool)
    (tests : Checks S q (rawSpot pq C u S A b))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (spotRoot pq C u S A b)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (Spot.rest A.d C u b) z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans (raw_close pm pq (poly_height pq) (space q) ok
    (((EditBudget.fixed pq 0).count_poly C pm pq).add (PolyBound.const 1))
    (Spot.cheap pq C u A.d b pm) (Spot.deep pq C u A.d b) A.fast A.before tests extra) ?_
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := sparse.repeats pm pq (poly_height pq)
  refine (rare.add rare).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Nearby.switch_error (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (A.d z).2.2.1
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    ((EditBudget.fixed pq 0).rich_at C Attention.noEdit z j) (u.run z j)
    b (Spot.rest A.d C u b z j) (Spot.rest_iff A.d C u b z j)
  simp only [magnitude,rawEvent]
  rw [← raw_event_height (Varying.positive q) hh S (enough q) room (Spot.rest A.d C u b) A z j]
  exact bound

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
