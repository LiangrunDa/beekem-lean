module

public import Proofs.BeeKEM.Security.SelectLevelsSummitCap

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

namespace Adaptive

open Distinct (Rank)
open Lottery.Retry (mean)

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

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (flexWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
include secure

include ph small in
theorem flex_window (fast : FlexFast T) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.FlexPaid (choose p c) T)
    (localOk : ∀ z a i ids, Veto.Local ((fix T i z) ids).value (p z a) (a.val+1) (q z+1)) :
    FlexSecure hh S T ↔ WindowSmall q (total (flexSide hh S p false T)) := by
  rw [flex_secure pm pq ph room ok small pr secure fast p paid localOk]
  constructor
  · rintro ⟨ε,tiny,lim⟩
    exact ⟨ε,tiny,fun z k pos _ ↦ lim z k pos⟩
  intro lim
  exact Timely.lift_small q lim (fun _ _ ↦ rfl) (flex_capped hh S p false T)

include ph small in
theorem flex_safe (fast : FlexFast T) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.FlexPaid (choose p c) T)
    (localOk : ∀ z a i ids, Veto.Local ((fix T i z) ids).value (p z a) (a.val+1) (q z+1))
    (yes : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a, ∀ i : Fin (Phase.Private.count r z),
      Summit.OnScores (hh z) (S.K z) (S.e z) (S.S z) k (p z a) a
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ ((fix T i.val z) (Derived.tags x)).value)) :
    FlexSecure hh S T :=
  (flex_window pm pq ph room ok small pr secure fast p paid localOk).mpr
    (flex_zero hh S p T yes)

end

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (rawWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T (Stored.doubled q) S.e
      (walletRoot (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S A))
include secure extra

include ph small in
theorem raw_window (fast : RawFast q A) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.RawPaid (choose p c) q A)
    (localOk : ∀ z a i, Veto.Local (fix A i z) (p z a) (a.val+1) (q z+1)) :
    RawSecure hh S A q ↔ WindowSmall q (total (rawSide hh S p false A)) := by
  rw [raw_secure pm pq ph room ok small pr secure extra fast p paid localOk]
  constructor
  · rintro ⟨ε,tiny,lim⟩
    exact ⟨ε,tiny,fun z k pos _ ↦ lim z k pos⟩
  intro lim
  exact Timely.lift_small q lim (fun _ _ ↦ rfl) (raw_capped hh S p false A)

include ph small in
theorem raw_safe (fast : RawFast q A) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.RawPaid (choose p c) q A)
    (localOk : ∀ z a i, Veto.Local (fix A i z) (p z a) (a.val+1) (q z+1))
    (yes : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a, ∀ i : Fin (Phase.Private.count r z),
      Summit.OnScores (hh z) (S.K z) (S.e z) (S.S z) k (p z a) a
        Data.unchanged (fun _ ↦ fix A i.val z)) :
    RawSecure hh S A q :=
  (raw_window pm pq ph room ok small pr secure extra fast p paid localOk).mpr
    (raw_zero hh S p A yes)

end

end Adaptive

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
