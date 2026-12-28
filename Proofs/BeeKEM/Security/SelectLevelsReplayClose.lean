module

public import Proofs.BeeKEM.Security.SelectLevelsReplayFamily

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

variable (C : ReplayMenu m q)
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

abbrev PublicEvent (m : Nat → Nat) := ∀ z, Nat → Transcript (User (m z)) → Prop

noncomputable def flexReplay : Paper.Menu P :=
  flexMenu (C.plans T.d) (C.code T.d) (Varying.positive q) S T.d T.player

noncomputable def rawReplay : Paper.Menu P :=
  rawMenu (C.plans A.d) (C.code A.d) (Varying.positive q) S A.d A.player

noncomputable def replayRoot :=
  rawRoot (C.plans A.d) (C.code A.d) (Varying.positive q) S A.d A.player

noncomputable def flexEvent (event : PublicEvent m) : Amount := fun z k ↦
  diff (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (S.S z) (fun _ ↦ event z k))

noncomputable def rawEvent (event : PublicEvent m) : Amount := fun z k ↦
  diff (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ event z k))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
include room

theorem flex_replay_miss (ok : C.Accurate T.d S) :
    Residual.Close (flexMiss (C.plans T.d) (Varying.positive q) S T.d T.player)
      (fun z k ↦ flexEvent hh S T (C.refusal T.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold ReplayMenu.Accurate at ok
  refine ok.mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := (C.entry z j (T.d z).2.2.1).error_le (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
  have eq := flex_event_height (Varying.positive q) hh S (enough q) room (C.refusal T.d) T z j
  simp only [magnitude,flexEvent]
  rw [← eq]
  exact bound

theorem raw_replay_miss (ok : C.Accurate A.d S) :
    Residual.Close (rawMiss (C.plans A.d) (Varying.positive q) S A.d A.player)
      (fun z k ↦ rawEvent hh S A (C.refusal A.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold ReplayMenu.Accurate at ok
  refine ok.mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := (C.entry z j (A.d z).2.2.1).error_le (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
  have eq := raw_event_height (Varying.positive q) hh S (enough q) room (C.refusal A.d) A z j
  simp only [magnitude,rawEvent]
  rw [← eq]
  exact bound

variable {hh S} (pm : PolyBound m) (pq : PolyBound q) (ok : S.Fast)
include pm pq ok

theorem flex_replay_close (acc : C.Accurate T.d S) (tests : Checks S q (flexReplay C S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (C.refusal T.d) z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (flex_replay_miss C hh S T room acc)
  exact flex_close pm pq (poly_height pq) (space q) ok (C.cheapRows.add (PolyBound.const 1))
    (C.cheap T.d pm pq) (C.deep T.d) T.fast T.before tests

theorem raw_replay_close (acc : C.Accurate A.d S) (tests : Checks S q (rawReplay C S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (replayRoot C S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (C.refusal A.d) z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (raw_replay_miss C hh S A room acc)
  exact raw_close pm pq (poly_height pq) (space q) ok (C.cheapRows.add (PolyBound.const 1))
    (C.cheap A.d pm pq) (C.deep A.d) A.fast A.before tests extra

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
