module

public import Proofs.BeeKEM.Security.SelectLevelsPrefixClockPlayer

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

def shortClock (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ PrefixClock.short k (d z).2.2.1

theorem shortClock_iff (d : Target.Selectors m q) (z k : Nat)
    (t : Transcript (User (m z))) :
    shortClock d z k t ↔ Screen.Accept k (d z).2.2.1.val t ∧
      ∃ x s, Query.compromise x s ∈ t.log ∧
        Scan.later t.log s x (max ((d z).2.2.1.val+1) (Scan.lastAdd t.log s x)) < k :=
  PrefixClock.short_iff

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

section
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.initial m q) (Varying.positive q) S))
include secure

theorem flex_clock_close (T : FlexCase P bits m q) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (shortClock T.d) z (clipped q z k)) := by
  have eq : flexReject (.initial m q) hh S T = flexEvent hh S T (shortClock T.d) := by
    funext z k
    have same : Wallet.rejected (Wallet.prefixMenu (m z) (q z)) k (T.d z).2.2.1 =
        shortClock T.d z k := funext fun t ↦ propext (PrefixClock.rejected _ _ t)
    unfold flexReject flexEvent Wallet.rate WalletMenu.initial
    simp only [same]
  rw [← eq]
  exact flex_wallet_close pm pq room ok _ _ (Checks.of_core secure T)

theorem flex_clock_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (shortClock T.d)) :=
  flex_test_close _ (flex_clock_close pm pq room ok secure)

include ph small in
theorem flex_clock_all :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (shortClock T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_clock_test pm pq room ok secure)

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_clock_close (A : RawCase P bits m q) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (shortClock A.d) z (clipped q z k)) := by
  have eq : rawReject (.initial m q) hh S A = rawEvent hh S A (shortClock A.d) := by
    funext z k
    have same : Wallet.rejected (Wallet.prefixMenu (m z) (q z)) k (A.d z).2.2.1 =
        shortClock A.d z k := funext fun t ↦ propext (PrefixClock.rejected _ _ t)
    unfold rawReject rawEvent Wallet.rate WalletMenu.initial
    simp only [same]
  rw [← eq]
  exact raw_wallet_close pm pq room ok _ _ (Checks.of_core secure A) (extra A)

theorem raw_clock_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (shortClock A.d)) :=
  raw_test_close _ (raw_clock_close pm pq room ok secure extra)

include ph small in
theorem raw_clock_all :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (shortClock A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_clock_test pm pq room ok secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
