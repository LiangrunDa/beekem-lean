module

public import Proofs.BeeKEM.Security.SelectLevelsVetoTotal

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

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (flexWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
include secure

theorem flex_pass (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (p : Tests P bits m σ) (paid : FlexPaid p T)
    (localOk : ∀ z i ids, Veto.Local ((fix T i z) ids).value (p z) ((c z).val+1) (q z+1)) :
    UniformSmall (flexKI S hh (tagged p true T)) := by
  apply Stored.flex_many pm pq room ok pr secure (flex_fast p true fast paid) c
  · intro z i ids
    rw [flex_player]
    exact Veto.ceiling (before z i ids) _
  · intro z i ids
    rw [flex_player]
    exact (localOk z i ids).clean.respects

theorem flex_iff (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (p : Tests P bits m σ) (paid : FlexPaid p T)
    (localOk : ∀ z i ids, Veto.Local ((fix T i z) ids).value (p z) ((c z).val+1) (q z+1)) :
    UniformSmall (flexKI S hh T) ↔ UniformSmall (flexKI S hh (tagged p false T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  have good := flex_pass (hh := hh) pm pq room ok pr secure fast c before p paid localOk
  simp only [Phase.Private.flex_eq] at good ⊢
  exact small_iff (flex_total hh S p T) good

include ph small in
theorem flex_secure (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (p : Tests P bits m σ) (paid : FlexPaid p T)
    (localOk : ∀ z i ids, Veto.Local ((fix T i z) ids).value (p z) ((c z).val+1) (q z+1)) :
    FlexSecure hh S T ↔ UniformSmall (flexKI S hh (tagged p false T)) :=
  (show FlexSecure hh S T ↔ UniformSmall (flexKI S hh T) from
    ⟨fun yes ↦ yes.1,flex_of_height hh hh S room room pm pq ph small T⟩).trans
      (flex_iff pm pq room ok pr secure fast c before p paid localOk)

end

section
variable (secure : Paper.Menu.Core S (Stored.doubled q) reveal
      (rawWallet (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T (Stored.doubled q) S.e
      (walletRoot (.initial m (Stored.doubled q)) (Varying.positive (Stored.doubled q)) S A))
include secure extra

theorem raw_pass (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (p : Tests P bits m σ) (paid : RawPaid p q A)
    (localOk : ∀ z i, Veto.Local (fix A i z) (p z) ((c z).val+1) (q z+1)) :
    UniformSmall (rawKI S hh (original p true A) q) := by
  apply Stored.raw_many pm pq room ok pr secure extra (raw_fast p true fast paid) c
  · intro z i
    rw [raw_player]
    exact Veto.ceiling (before z i) _
  · intro z i
    rw [raw_player]
    exact (localOk z i).clean.respects

theorem raw_iff (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (p : Tests P bits m σ) (paid : RawPaid p q A)
    (localOk : ∀ z i, Veto.Local (fix A i z) (p z) ((c z).val+1) (q z+1)) :
    UniformSmall (rawKI S hh A q) ↔ UniformSmall (rawKI S hh (original p false A) q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  have good := raw_pass (hh := hh) pm pq room ok pr secure extra fast c before p paid localOk
  simp only [Phase.Private.raw_eq] at good ⊢
  exact small_iff (raw_total hh S p A) good

include ph small in
theorem raw_secure (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (p : Tests P bits m σ) (paid : RawPaid p q A)
    (localOk : ∀ z i, Veto.Local (fix A i z) (p z) ((c z).val+1) (q z+1)) :
    RawSecure hh S A q ↔ UniformSmall (rawKI S hh (original p false A) q) :=
  (show RawSecure hh S A q ↔ UniformSmall (rawKI S hh A q) from
    ⟨fun yes ↦ yes.1,raw_of_height hh hh S room room pm pq ph small A⟩).trans
      (raw_iff pm pq room ok pr secure extra fast c before p paid localOk)

end

end Screening

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
