module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyFamily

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

variable {R : Nat → Nat} (D : EditBudget q R) (C : References m q) (r : Threshold R)
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexNear : Paper.Menu P :=
  flexMenu (D.plans C r T.d) (D.code C r T.d) (Varying.positive q) S T.d T.player

noncomputable def rawNear : Paper.Menu P :=
  rawMenu (D.plans C r A.d) (D.code C r A.d) (Varying.positive q) S A.d A.player

noncomputable def nearRoot :=
  rawRoot (D.plans C r A.d) (D.code C r A.d) (Varying.positive q) S A.d A.player

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

namespace EditBudget

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : Sparse S)
include room sparse pm pq

theorem flex_miss :
    Residual.Close (flexMiss (D.plans C r T.d) (Varying.positive q) S T.d T.player)
      (fun z k ↦ flexEvent hh S T (C.pending r T.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Nearby.error_le (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
    (D.rich_at C r z j)
  have eq := flex_event_height (Varying.positive q) hh S (enough q) room (C.pending r T.d) T z j
  simp only [magnitude,flexEvent]
  rw [← eq]
  exact bound

theorem raw_miss :
    Residual.Close (rawMiss (D.plans C r A.d) (Varying.positive q) S A.d A.player)
      (fun z k ↦ rawEvent hh S A (C.pending r A.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Nearby.error_le (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    (D.rich_at C r z j)
  have eq := raw_event_height (Varying.positive q) hh S (enough q) room (C.pending r A.d) A z j
  simp only [magnitude,rawEvent]
  rw [← eq]
  exact bound

variable {hh S} (ok : S.Fast)
include ok

theorem flex_near
    (tests : Checks S q (flexNear D C r S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (C.pending r T.d) z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (D.flex_miss C r hh S T pm pq room sparse)
  exact flex_close pm pq (poly_height pq) (space q) ok ((D.count_poly C pm pq).add (PolyBound.const 1))
    (D.cheap C r T.d pm pq) (D.deep C r T.d) T.fast T.before tests

theorem raw_near
    (tests : Checks S q (rawNear D C r S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D C r S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (C.pending r A.d) z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (D.raw_miss C r hh S A pm pq room sparse)
  exact raw_close pm pq (poly_height pq) (space q) ok ((D.count_poly C pm pq).add (PolyBound.const 1))
    (D.cheap C r A.d pm pq) (D.deep C r A.d) A.fast A.before tests extra

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
