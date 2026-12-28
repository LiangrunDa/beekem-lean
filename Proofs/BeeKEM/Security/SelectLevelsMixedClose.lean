module

public import Proofs.BeeKEM.Security.SelectLevelsMixedFamily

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

namespace MixedBudget

variable (D : MixedBudget) (pm : PolyBound m) (pq : PolyBound q)
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : Sparse S)
include room sparse

theorem flex_miss (few : UniformSmall (D.flexOver S T)) :
    Residual.Close (flexMiss ((D.menu pm pq).plans T.d) (Varying.positive q) S T.d T.player)
      (fun z k ↦ flexEvent hh S T (denied T.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Mixed.error_le (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (D.pos z) (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
  have eq := flex_event_height (Varying.positive q) hh S (enough q) room (denied T.d) T z j
  simp only [magnitude,flexEvent]
  rw [← eq]
  exact bound

theorem raw_miss (few : UniformSmall (D.rawOver S A)) :
    Residual.Close (rawMiss ((D.menu pm pq).plans A.d) (Varying.positive q) S A.d A.player)
      (fun z k ↦ rawEvent hh S A (denied A.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Mixed.error_le (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (D.pos z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
  have eq := raw_event_height (Varying.positive q) hh S (enough q) room (denied A.d) A z j
  simp only [magnitude,rawEvent]
  rw [← eq]
  exact bound

variable {hh S} (ok : S.Fast)
include ok

theorem flex_close_to_denied (few : UniformSmall (D.flexOver S T))
    (tests : Checks S q (flexReplay (D.menu pm pq) S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (denied T.d) z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (D.flex_miss pm pq hh S T room sparse few)
  let C := D.menu pm pq
  exact flex_close pm pq (poly_height pq) (space q) ok (C.cheapRows.add (PolyBound.const 1))
    (C.cheap T.d pm pq) (C.deep T.d) T.fast T.before tests

theorem raw_close_to_denied (few : UniformSmall (D.rawOver S A))
    (tests : Checks S q (rawReplay (D.menu pm pq) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (replayRoot (D.menu pm pq) S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (denied A.d) z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (D.raw_miss pm pq hh S A room sparse few)
  let C := D.menu pm pq
  exact raw_close pm pq (poly_height pq) (space q) ok (C.cheapRows.add (PolyBound.const 1))
    (C.cheap A.d pm pq) (C.deep A.d) A.fast A.before tests extra

end MixedBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
