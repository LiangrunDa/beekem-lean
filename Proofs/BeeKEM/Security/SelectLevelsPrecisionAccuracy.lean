module

public import Proofs.BeeKEM.Security.SelectLevelsPrecision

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

variable (pm : PolyBound m) (pq : PolyBound q) {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : ActiveSparse S) {p r : PublicEvent m}
include pm pq room sparse

variable (ok : S.Fast) {R : Nat → Nat} (D : EditBudget q R) (C : References m q) (th : Threshold R)
include ok

theorem flex_active_accuracy {a : Nat} (T : FlexCase P bits m q)
    (tests : Checks S q (flexNear D C th S T))
    (between : BetweenEvents q p (C.pending th T.d) r)
    (few : AccurateOn bits (a+2) (flexMass hh S T r)) :
    Accuracy a (magnitude fun z k ↦ (totalFlex hh S T.player) z k -
      flexEvent hh S T p z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q)]
  refine accurate_close (t := fun z k ↦ flexEvent hh S T p z (clipped q z k))
    (flex_close pm pq (poly_height pq) (space q) ok
    ((D.count_poly C pm pq).add (PolyBound.const 1))
    (D.cheap C th T.d pm pq) (D.deep C th T.d) T.fast T.before tests) ?_
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := sparse.repeats pm pq (poly_height pq)
  refine (((rare.add rare).accuracy (a+2)).add few).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := Replay.Nearby.active_error (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (T.d z).2.2.1
    (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
    (D.rich_at C th z j) (p z j) (r z j)
    (between z j (clipped_pos q z pos) (clipped_le q z k))
  simp only [magnitude,flexEvent,flexMass]
  rw [← flex_event_height (Varying.positive q) hh S (enough q) room p T z j,
    ← flex_event_height (Varying.positive q) hh S (enough q) room r T z j]
  exact bound

theorem raw_active_accuracy {a : Nat} (A : RawCase P bits m q)
    (tests : Checks S q (rawNear D C th S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D C th S A))
    (between : BetweenEvents q p (C.pending th A.d) r)
    (few : AccurateOn bits (a+2) (rawMass hh S A r)) :
    Accuracy a (magnitude fun z k ↦ (totalRaw m q h hh S A.player) z k -
      rawEvent hh S A p z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q)]
  refine accurate_close (t := fun z k ↦ rawEvent hh S A p z (clipped q z k))
    (raw_close pm pq (poly_height pq) (space q) ok
    ((D.count_poly C pm pq).add (PolyBound.const 1))
    (D.cheap C th A.d pm pq) (D.deep C th A.d) A.fast A.before tests extra) ?_
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := sparse.repeats pm pq (poly_height pq)
  refine (((rare.add rare).accuracy (a+2)).add few).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := Replay.Nearby.active_error (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (A.d z).2.2.1
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    (D.rich_at C th z j) (p z j) (r z j)
    (between z j (clipped_pos q z pos) (clipped_le q z k))
  simp only [magnitude,rawEvent,rawMass]
  rw [← raw_event_height (Varying.positive q) hh S (enough q) room p A z j,
    ← raw_event_height (Varying.positive q) hh S (enough q) room r A z j]
  exact bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
