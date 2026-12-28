module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowStrip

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

namespace Shorter

theorem gap_iff {x y : Amount} (base : WindowSmall q y)
    (cap : ∀ z k, x z k = x z (clipped q z k)) :
    UniformSmall (magnitude x) ↔ WindowSmall q (fun z k ↦ x z k - y z k) := by
  rw [← window_iff]
  apply Residual.Close.iff_small
  refine ((window_iff q y).mpr base).mono fun z k _ ↦ ?_
  simp only [magnitude,← cap z k,sub_sub_cancel,le_refl]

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
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.initial m q) (Varying.positive q) S))
include secure

theorem flex_base (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (b : Nat → Nat) (hb : ∀ z, 0 < b z) :
    WindowSmall q (flexBase hh S c b T) := by
  apply Pinned.along
  intro w
  have cheap := flex_fast pq S.fill w c b hb fast
  have bound := Timely.flex_along (hh := hh) pm pq room ok pr secure cheap (cut w b hb) c (by
    intro z i ids
    rw [flex_player]
    exact Narrow.within _ _ _ (before z i ids))
  simpa only [magnitude,flex_total] using bound

theorem flex_iff (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (b : Nat → Nat) (hb : ∀ z, 0 < b z) :
    UniformSmall (flexKI S hh T) ↔
      WindowSmall q (fun z k ↦ totalFlex hh S T z k - flexBase hh S c b T z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq]
  exact gap_iff (flex_base pm pq room ok pr secure fast c before b hb)
    (Disclosure.flex_capped hh S T)

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_base (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (b : Nat → Nat) (hb : ∀ z, 0 < b z) :
    WindowSmall q (rawBase hh S c b A) := by
  apply Pinned.along
  intro w
  have cheap := raw_fast pq S.fill w c b hb fast
  have bound := Timely.raw_along (hh := hh) pm pq room ok pr secure extra cheap (cut w b hb) c (by
    intro z i
    rw [raw_player]
    exact Narrow.within _ _ _ (before z i))
  simpa only [magnitude,raw_total] using bound

theorem raw_iff (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (b : Nat → Nat) (hb : ∀ z, 0 < b z) :
    UniformSmall (rawKI S hh A q) ↔
      WindowSmall q (fun z k ↦ totalRaw m q h hh S A z k - rawBase hh S c b A z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq]
  exact gap_iff (raw_base pm pq room ok pr secure extra fast c before b hb)
    (Disclosure.raw_capped hh S A)

end

end Shorter

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
