module

public import Proofs.BeeKEM.Security.SelectLevelsPending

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
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

def WalletMenu.cuts (pm : PolyBound m) (pq : PolyBound q) (R : Nat) : WalletMenu m q where
  size z := Neighborhood.radix (m z) (q z) * Neighborhood.size (m z) (q z) R
  poly :=
    let one := PolyBound.const 1
    (((pm.add one).add (pq.add one)).add one).mul (Neighborhood.poly pm pq R)
  menu z _ := Wallet.variations (Wallet.serial (m z) (q z)) R

variable (pm : PolyBound m) (pq : PolyBound q) (R : Nat)

section
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexPending : Amount := fun z k ↦
  diff (Wallet.crossingRate R (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z))

noncomputable def rawPending : Amount := fun z k ↦
  diff (Wallet.crossingRate R (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z))

theorem flex_pending_eq :
    flexReject (.cuts pm pq R) hh S T = flexPending R hh S T := by
  funext z k
  exact congrArg diff (Wallet.rate_variations R _ _ _ _ _ _ _ _)

theorem raw_pending_eq :
    rawReject (.cuts pm pq R) hh S A = rawPending R hh S A := by
  funext z k
  exact congrArg diff (Wallet.rate_variations R _ _ _ _ _ _ _ _)

theorem flex_short (z k : Nat) (short : (T.d z).2.2.1.val < R ∨ q z ≤ 2*R+2) :
    flexPending R hh S T z k = flexBlocked hh S T z k :=
  congrArg diff (Wallet.short_rate R _ _ _ _ _ _ _ _ (Actor.tagged_limit (fix T.player 0) z) short)

theorem raw_short (z k : Nat) (short : (A.d z).2.2.1.val < R ∨ q z ≤ 2*R+2) :
    rawPending R hh S A z k = rawBlocked hh S A z k :=
  congrArg diff (Wallet.short_rate R _ _ _ _ _ _ _ _
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) short)

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (small : Negligible S.honestError)

include pm pq ph room ok small

theorem flex_crossings
    (secure : Paper.Menu.Core S q reveal (flexWallet (.cuts pm pq R) hh S)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexPending R hh S T) := by
  rw [flex_wallet pm pq ph room ok small (fun _ ↦ .cuts pm pq R) secure]
  exact forall_congr' fun T ↦ Iff.of_eq (congrArg (WindowSmall q) (flex_pending_eq pm pq R hh S T))

theorem raw_crossings
    (secure : Paper.Menu.Core S q reveal (rawWallet (.cuts pm pq R) hh S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (walletRoot (.cuts pm pq R) hh S A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawPending R hh S A) := by
  rw [raw_wallet pm pq ph room ok small (fun _ ↦ .cuts pm pq R) secure extra]
  exact forall_congr' fun A ↦ Iff.of_eq (congrArg (WindowSmall q) (raw_pending_eq pm pq R hh S A))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
