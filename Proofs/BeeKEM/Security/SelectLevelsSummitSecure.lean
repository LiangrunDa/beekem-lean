module

public import Proofs.BeeKEM.Security.SelectLevelsSummitScreen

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

theorem flex_pass (fast : FlexFast T) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.FlexPaid (choose p c) T)
    (localOk : ∀ z a i ids, Veto.Local ((fix T i z) ids).value (p z a) (a.val+1) (q z+1)) :
    Each (flexSide hh S p true T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  intro c
  have cheap := flex_fast c pq (Screening.flex_fast (choose p c) true fast (paid c))
  have good : UniformSmall (flexKI S hh (tagged c (Screening.tagged (choose p c) true T))) := by
    apply Stored.flex_many pm pq room ok pr secure cheap c
    · intro z i ids
      rw [flex_player]
      exact Summit.ceiling_part _ _
    · intro z i ids
      rw [flex_player]
      apply Summit.respects
      rw [Screening.flex_player]
      exact (localOk z (c z) i ids).clean.respects
  rw [Phase.Private.flex_eq] at good
  refine good.mono fun z k _ ↦ ?_
  simp only [magnitude,flex_side,le_refl]

theorem flex_iff (fast : FlexFast T) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.FlexPaid (choose p c) T)
    (localOk : ∀ z a i ids, Veto.Local ((fix T i z) ids).value (p z a) (a.val+1) (q z+1)) :
    UniformSmall (flexKI S hh T) ↔ UniformSmall (magnitude (total (flexSide hh S p false T))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq]
  exact residual (flex_total hh S T) (flex_split hh S p T)
    (flex_pass pm pq room ok pr secure fast p paid localOk) pq

include ph small in
theorem flex_secure (fast : FlexFast T) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.FlexPaid (choose p c) T)
    (localOk : ∀ z a i ids, Veto.Local ((fix T i z) ids).value (p z a) (a.val+1) (q z+1)) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (total (flexSide hh S p false T))) :=
  (show FlexSecure hh S T ↔ UniformSmall (flexKI S hh T) from
    ⟨fun yes ↦ yes.1,flex_of_height hh hh S room room pm pq ph small T⟩).trans
      (flex_iff pm pq room ok pr secure fast p paid localOk)

end

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (rawWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T (Stored.doubled q) S.e
      (walletRoot (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S A))
include secure extra

theorem raw_pass (fast : RawFast q A) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.RawPaid (choose p c) q A)
    (localOk : ∀ z a i, Veto.Local (fix A i z) (p z a) (a.val+1) (q z+1)) :
    Each (rawSide hh S p true A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  intro c
  have cheap := raw_fast c pq (Screening.raw_fast (choose p c) true fast (paid c))
  have good : UniformSmall (rawKI S hh (original c (Screening.original (choose p c) true A)) q) := by
    apply Stored.raw_many pm pq room ok pr secure extra cheap c
    · intro z i
      rw [raw_player]
      exact Summit.ceiling_part _ _
    · intro z i
      rw [raw_player]
      apply Summit.respects
      rw [Screening.raw_player]
      exact (localOk z (c z) i).clean.respects
  rw [Phase.Private.raw_eq] at good
  refine good.mono fun z k _ ↦ ?_
  simp only [magnitude,raw_side,le_refl]

theorem raw_iff (fast : RawFast q A) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.RawPaid (choose p c) q A)
    (localOk : ∀ z a i, Veto.Local (fix A i z) (p z a) (a.val+1) (q z+1)) :
    UniformSmall (rawKI S hh A q) ↔ UniformSmall (magnitude (total (rawSide hh S p false A))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq]
  exact residual (raw_total hh S q A) (raw_split hh S p A)
    (raw_pass pm pq room ok pr secure extra fast p paid localOk) pq

include ph small in
theorem raw_secure (fast : RawFast q A) (p : Checks P bits m q σ)
    (paid : ∀ c : Rank q, Screening.RawPaid (choose p c) q A)
    (localOk : ∀ z a i, Veto.Local (fix A i z) (p z a) (a.val+1) (q z+1)) :
    RawSecure hh S A q ↔ UniformSmall (magnitude (total (rawSide hh S p false A))) :=
  (show RawSecure hh S A q ↔ UniformSmall (rawKI S hh A q) from
    ⟨fun yes ↦ yes.1,raw_of_height hh hh S room room pm pq ph small A⟩).trans
      (raw_iff pm pq room ok pr secure extra fast p paid localOk)

end

end Adaptive

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
