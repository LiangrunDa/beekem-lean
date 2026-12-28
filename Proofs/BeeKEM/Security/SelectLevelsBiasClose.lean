module

public import Proofs.BeeKEM.Security.SelectLevelsBiasFamily
public import Proofs.BeeKEM.Security.SelectLevelsHeightPending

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

variable {R : Nat → Nat} (D : Budgeted q R)
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexBias : Paper.Menu P :=
  flexMenu (D.plans T.d) (D.code T.d) (Varying.positive q) S T.d T.player

noncomputable def rawBias : Paper.Menu P :=
  rawMenu (D.plans A.d) (D.code A.d) (Varying.positive q) S A.d A.player

noncomputable def biasRoot :=
  rawRoot (D.plans A.d) (D.code A.d) (Varying.positive q) S A.d A.player

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
include room

theorem flex_bias_miss :
    flexMiss (D.plans T.d) (Varying.positive q) S T.d T.player =
      fun z k ↦ flexPending (R z) hh S T z (clipped q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  funext z k
  let j := clipped q z k
  have eq := Biased.missed (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
    (D.covers m z) (D.enough z)
  exact congrArg diff (eq.trans (flex_event_height (Varying.positive q) hh S (enough q) room
    (fun z k ↦ Wallet.pending (R z) k (T.d z).2.2.1) T z j))

theorem raw_bias_miss :
    rawMiss (D.plans A.d) (Varying.positive q) S A.d A.player =
      fun z k ↦ rawPending (R z) hh S A z (clipped q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  funext z k
  let j := clipped q z k
  have eq := Biased.missed (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    (D.covers m z) (D.enough z)
  exact congrArg diff (eq.trans (raw_event_height (Varying.positive q) hh S (enough q) room
    (fun z k ↦ Wallet.pending (R z) k (A.d z).2.2.1) A z j))

variable {hh S} (pm : PolyBound m) (pq : PolyBound q) (ok : S.Fast)
include pm pq ok

theorem flex_bias_close (tests : Checks S q (flexBias D S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPending (R z) hh S T z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q),← flex_bias_miss D hh S T room]
  exact flex_close pm pq (poly_height pq) (space q) ok ((D.count_poly pm pq).add (PolyBound.const 1))
    (D.cheap T.d pm pq) (D.deep T.d) T.fast T.before tests

theorem raw_bias_close (tests : Checks S q (rawBias D S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (biasRoot D S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPending (R z) hh S A z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q),← raw_bias_miss D hh S A room]
  exact raw_close pm pq (poly_height pq) (space q) ok ((D.count_poly pm pq).add (PolyBound.const 1))
    (D.cheap A.d pm pq) (D.deep A.d) A.fast A.before tests extra

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
