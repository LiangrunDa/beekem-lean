module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsSafe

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

def BetweenEvents (q : Nat → Nat) (p r exception : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Replay.RealLog (q z) (Varying.positive q z) k t →
    (p z k t → r z k t) ∧ (r z k t → p z k t ∨ exception z k t)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : Sparse S) {p r : PublicEvent m}
include pm pq room sparse
variable {exception : PublicEvent m}

theorem BetweenEvents.flex_close (T : FlexCase P bits m q)
    (part : BetweenEvents q p r exception) (few : UniformSmall (flexMass hh S T exception)) :
    Residual.Close (fun z k ↦ flexEvent hh S T r z (clipped q z k))
      (fun z k ↦ flexEvent hh S T p z (clipped q z k)) := by
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := Replay.signed (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z)
    (fun _ ↦ p z j) (fun _ ↦ r z j) (fun _ ↦ exception z j) fun b v inj ↦
      part z j (clipped_pos q z pos) (clipped_le q z k) _
        (Replay.real_endpoint (Varying.positive q z) (S.K z) (S.e z)
          (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z)
          (Actor.tagged_limit (fix T.player 0) z) (space q z) b v inj)
  simp only [magnitude,flexEvent,flexMass]
  rw [← flex_event_height (Varying.positive q) hh S (enough q) room p T z j,
    ← flex_event_height (Varying.positive q) hh S (enough q) room r T z j,
    ← flex_event_height (Varying.positive q) hh S (enough q) room exception T z j]
  exact bound

theorem BetweenEvents.raw_close (A : RawCase P bits m q)
    (part : BetweenEvents q p r exception) (few : UniformSmall (rawMass hh S A exception)) :
    Residual.Close (fun z k ↦ rawEvent hh S A r z (clipped q z k))
      (fun z k ↦ rawEvent hh S A p z (clipped q z k)) := by
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := Replay.signed (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (fun _ ↦ p z j) (fun _ ↦ r z j) (fun _ ↦ exception z j) fun b v inj ↦
      part z j (clipped_pos q z pos) (clipped_le q z k) _
        (Replay.real_endpoint (Varying.positive q z) (S.K z) (S.e z)
          Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z)
          (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) b v inj)
  simp only [magnitude,rawEvent,rawMass]
  rw [← raw_event_height (Varying.positive q) hh S (enough q) room p A z j,
    ← raw_event_height (Varying.positive q) hh S (enough q) room r A z j,
    ← raw_event_height (Varying.positive q) hh S (enough q) room exception A z j]
  exact bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
