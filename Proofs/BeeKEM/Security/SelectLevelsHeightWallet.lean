module

public import Proofs.BeeKEM.Security.SelectLevelsHeightAll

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

section
variable {r H : Nat → Nat} (hh : ∀ z, 0 < h z) (hH : ∀ z, 0 < H z)
    (S : Setup P bits) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (upper : ∀ z, Nat.clog 2 (q z+2) ≤ H z)

include room upper

variable (p : ∀ z : Nat, Nat → Transcript (User (m z)) → Prop)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

theorem flex_event_height (z k : Nat) :
    Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
      k (flexPlayer T.player 0 z) (S.S z) (fun _ ↦ p z k) =
    Groups.originalRate (q := q z) (hH z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
      k (flexPlayer T.player 0 z) (S.S z) (fun _ ↦ p z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact Height.original (hh z) (S.K z) (S.e z) (S.S z) (S.independent z) k _
    (Actor.tagged_limit (fix T.player 0) z) (room z) (hH z) (upper z)
    (fun names op y ↦ S.enc z ((P z).share (names (Repeated.slot (q z) op)) (S.decode z y)))
    (fun _ ↦ p z k)

theorem raw_event_height (z k : Nat) :
    Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z) Data.unchanged
      k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ p z k) =
    Groups.originalRate (q := q z) (hH z) (S.K z) (S.e z) Data.unchanged
      k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ p z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact Height.original (hh z) (S.K z) (S.e z) (S.S z) (S.independent z) k
    (fun _ ↦ rawPlayer q A.player 0 z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (room z) (hH z) (upper z) Data.unchanged (fun _ ↦ p z k)

theorem flex_reject_height (C : WalletMenu m q) :
    flexReject C hh S T = flexReject C hH S T := by
  funext z k
  exact congrArg diff (flex_event_height hh hH S room upper
    (fun z k ↦ Wallet.rejected (C.menu z k) k (T.d z).2.2.1) T z k)

theorem raw_reject_height (C : WalletMenu m q) :
    rawReject C hh S A = rawReject C hH S A := by
  funext z k
  exact congrArg diff (raw_event_height hh hH S room upper
    (fun z k ↦ Wallet.rejected (C.menu z k) k (A.d z).2.2.1) A z k)

end

theorem space (q : Nat → Nat) (z : Nat) :
    Nat.clog 2 (q z+2) < height q z := Nat.lt_succ_self _

theorem enough (q : Nat → Nat) (z : Nat) :
    Nat.clog 2 (q z+2) ≤ height q z := (space q z).le

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast)

include pm pq room ok

theorem flex_wallet_close (C : WalletMenu m q) (T : FlexCase P bits m q)
    (tests : Checks S q (flexWallet C (Varying.positive q) S T)) :
    Residual.Close (totalFlex hh S T.player) (fun z k ↦ flexReject C hh S T z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q),
    flex_reject_height hh (Varying.positive q) S room (enough q),← flexMiss_reject C _ _ _ (space q)]
  exact flex_close pm pq (poly_height pq) (space q) ok (C.poly.add (PolyBound.const 1))
    (C.cheap _ T.d pm pq) (C.deep _ T.d) T.fast T.before tests

theorem raw_wallet_close (C : WalletMenu m q) (A : RawCase P bits m q)
    (tests : Checks S q (rawWallet C (Varying.positive q) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (walletRoot C (Varying.positive q) S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawReject C hh S A z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q),
    raw_reject_height hh (Varying.positive q) S room (enough q),← rawMiss_reject C _ _ _ (space q)]
  exact raw_close pm pq (poly_height pq) (space q) ok (C.poly.add (PolyBound.const 1))
    (C.cheap _ A.d pm pq) (C.deep _ A.d) A.fast A.before tests extra

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
