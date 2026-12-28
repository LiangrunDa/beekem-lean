module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesValue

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

namespace Directory

open Varying (height poly_height)
open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (D : Directory m q) {p : PublicEvent m}

def Realizes (d : Target.Selectors m q) (p : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 →
    (D.book z k).Sound k (d z).2.2.1 ∧ (D.book z k).Unique ∧
    ∀ t, Replay.RealLog (q z) (Varying.positive q z) k t →
      (p z k t ↔ (D.book z k).covered (Varying.positive q z) k (d z).2.2.1 t)

theorem Realizes.positive {D : Directory m q} {d : Target.Selectors m q}
    (yes : D.Realizes d p) : D.Positive :=
  fun z k pos le ↦ (D.book z k).positive k (d z).2.2.1 (yes z k pos le).1

include pm pq room ok

section
variable (T : FlexCase P bits m q)

theorem flex_event (yes : D.Realizes T.d p) (sparse : ActiveSparse S)
    (sec : Checks S q (D.flexTests (Varying.positive q) S T)) :
    WindowSmall q (flexEvent hh S T p) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have small := D.flex_value T pm pq (poly_height pq) (space q) ok yes.positive sec
  have near : Residual.Close (fun z k ↦ D.flexValue (Varying.positive q) S T z (clipped q z k))
      (fun z k ↦ flexEvent hh S T p z (clipped q z k)) := by
    have rare := sparse.repeats pm pq (poly_height pq)
    refine (rare.add rare).mono fun z k pos ↦ ?_
    let j := clipped q z k
    obtain ⟨sound,unique,eq⟩ := yes z j (clipped_pos q z pos) (clipped_le q z k)
    simp only [magnitude,flexEvent]
    rw [← flex_event_height (Varying.positive q) hh S (enough q) room p T z j]
    exact (D.book z j).error (Varying.positive q z) j (T.d z).2.2.1 (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T.player 0 z) (S.S z)
      (Actor.tagged_limit (fix T.player 0) z) (space q z) sound unique (p z j) eq
  exact (window_iff _ _).mp (near.iff_small.mp ((window_iff _ _).mpr small))

theorem flex_registered (yes : D.Realizes T.d p)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ D.flexTests (Varying.positive q) S T)) :
    WindowSmall q (flexEvent hh S T p) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact D.flex_event pm pq room ok T yes sparse (Checks.of_core core ())

end

section
variable (A : RawCase P bits m q)

theorem raw_event (yes : D.Realizes A.d p) (sparse : ActiveSparse S)
    (sec : Checks S q (D.rawTests (Varying.positive q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (D.rootTests (Varying.positive q) S A)) :
    WindowSmall q (rawEvent hh S A p) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have small := D.raw_value A pm pq (poly_height pq) (space q) ok yes.positive sec out
  have near : Residual.Close (fun z k ↦ D.rawValue (Varying.positive q) S A z (clipped q z k))
      (fun z k ↦ rawEvent hh S A p z (clipped q z k)) := by
    have rare := sparse.repeats pm pq (poly_height pq)
    refine (rare.add rare).mono fun z k pos ↦ ?_
    let j := clipped q z k
    obtain ⟨sound,unique,eq⟩ := yes z j (clipped_pos q z pos) (clipped_le q z k)
    simp only [magnitude,rawEvent]
    rw [← raw_event_height (Varying.positive q) hh S (enough q) room p A z j]
    exact (D.book z j).error (Varying.positive q z) j (A.d z).2.2.1 (S.K z) (S.e z)
      Data.unchanged (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
      (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) sound unique (p z j) eq
  exact (window_iff _ _).mp (near.iff_small.mp ((window_iff _ _).mpr small))

theorem raw_registered (yes : D.Realizes A.d p)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ D.rawTests (Varying.positive q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (D.rootTests (Varying.positive q) S A)) :
    WindowSmall q (rawEvent hh S A p) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact D.raw_event pm pq room ok A yes sparse (Checks.of_core core ()) out

end

end Directory

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
