module

public import Proofs.BeeKEM.Security.SelectLevelsVetoZero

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Screening

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pr : PolyBound r)

include pm pq room ok pr

open Lottery.Retry (mean)

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (flexWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
include secure

include ph small in
theorem flex_safe (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (p : Tests P bits m σ) (paid : FlexPaid p T)
    (localOk : ∀ z i ids, Veto.Local ((fix T i z) ids).value (p z) ((c z).val+1) (q z+1))
    (yes : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ i : Fin (Phase.Private.count r z),
      Veto.OnScores (hh z) (S.K z) (S.e z) (S.S z) (p z) k (q z)
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ ((fix T i.val z) (Derived.tags x)).value)) :
    FlexSecure hh S T := by
  apply (flex_secure pm pq ph room ok small pr secure fast c before p paid localOk).mpr
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq]
  refine Timely.lift_small q ?_ (fun _ _ ↦ rfl) (Disclosure.flex_capped hh S (tagged p false T))
  refine ⟨_,Negligible.zero,fun z k pos cap ↦ ?_⟩
  have eq : totalFlex hh S (tagged p false T) z k = 0 := by
    unfold totalFlex Phase.Randomize.avg
    refine Eq.trans ?_ (Lottery.Retry.mean_const (Phase.Private.positive r z) (0 : ℝ))
    apply congrArg mean
    funext i
    exact Veto.flex_zero (hh z) (S.K z) (S.e z) (S.S z) (p z) k
      (S.enc z) (S.decode z) (fix T i.val z) (yes z k pos cap i)
  simp [eq]

end

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (rawWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T (Stored.doubled q) S.e
      (walletRoot (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S A))
include secure extra

include ph small in
theorem raw_safe (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (p : Tests P bits m σ) (paid : RawPaid p q A)
    (localOk : ∀ z i, Veto.Local (fix A i z) (p z) ((c z).val+1) (q z+1))
    (yes : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ i : Fin (Phase.Private.count r z),
      Veto.OnScores (hh z) (S.K z) (S.e z) (S.S z) (p z) k (q z)
        Data.unchanged (fun _ ↦ fix A i.val z)) :
    RawSecure hh S A q := by
  apply (raw_secure pm pq ph room ok small pr secure extra fast c before p paid localOk).mpr
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq]
  refine Timely.lift_small q ?_ (fun _ _ ↦ rfl) (Disclosure.raw_capped hh S (original p false A))
  refine ⟨_,Negligible.zero,fun z k pos cap ↦ ?_⟩
  have eq : totalRaw m q h hh S (original p false A) z k = 0 := by
    unfold totalRaw Phase.Randomize.avg
    refine Eq.trans ?_ (Lottery.Retry.mean_const (Phase.Private.positive r z) (0 : ℝ))
    apply congrArg mean
    funext i
    exact Veto.raw_zero (hh z) (S.K z) (S.e z) (S.S z) (p z) k
      (q z) (fix A i.val z) (yes z k pos cap i)
  simp [eq]

end

end Screening

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
