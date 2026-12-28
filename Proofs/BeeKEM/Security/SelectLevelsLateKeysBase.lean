module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysEmpty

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

namespace Timely

variable (pq : PolyBound q) (S : Setup P bits) (w : Schedule q)

def flex (T : FlexCase P bits m q) : FlexCase P bits m q :=
  ⟨_,T.d,tagged T.d w (PublicKeys.tagged S.fill w T.player),
    flex_fast pq (PublicKeys.flex_fast pq T.fast _ _) _ _,
    flex_before (PublicKeys.flex_before T.before _ _) _ _⟩

def raw (A : RawCase P bits m q) : RawCase P bits m q :=
  ⟨_,A.d,original A.d w (PublicKeys.original S.fill w A.player),
    raw_fast pq (PublicKeys.raw_fast pq A.fast _ _) _ _,
    raw_before (PublicKeys.raw_before A.before _ _) _ _⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexBase : Amount :=
  fun z k ↦ diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
    (fun ids ↦ LateKeys.player (S.fill z) (LateKeys.allow k (T.d z).2.2.1)
      (flexPlayer T.player 0 z ids)) k)

noncomputable def rawBase : Amount :=
  fun z k ↦ diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
    (LateKeys.player (S.fill z) (LateKeys.allow k (A.d z).2.2.1) (rawPlayer q A.player 0 z)) k)

theorem flex_total (z : Nat) :
    totalFlex hh S (flex pq S w T).player z (w.win z) = flexBase S hh T z (w.win z) := by
  unfold flex totalFlex
  rw [one_tape,Residual.flexTotal]
  dsimp only
  rw [flex_player,PublicKeys.flex_player,LateKeys.flex_rate]
  rfl

theorem raw_total (z : Nat) :
    totalRaw m q h hh S (raw pq S w A).player z (w.win z) = rawBase S hh A z (w.win z) := by
  unfold raw totalRaw
  rw [one_tape,Residual.rawTotal]
  dsimp only
  rw [raw_player,PublicKeys.raw_player,LateKeys.raw_rate]
  rfl

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh S} {reveal : Bool}
    (pm : PolyBound m) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

section
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.initial m q) (Varying.positive q) S))
include secure

theorem flex_base (T : FlexCase P bits m q) :
    WindowSmall q (flexBase S hh T) := by
  apply Pinned.along
  intro t
  have good := flex_complies (hh := hh) pm pq room ok secure (flex pq S t T) t
  have proof := good (by
    intro z ids
    simp only [flex,flex_player]
    exact LateKeys.complies _ _)
  simpa only [magnitude,flex_total] using proof

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_base (A : RawCase P bits m q) :
    WindowSmall q (rawBase S hh A) := by
  apply Pinned.along
  intro t
  have good := raw_complies (hh := hh) pm pq room ok secure extra (raw pq S t A) t
  have proof := good (by
    intro z
    simp only [raw,raw_player]
    exact LateKeys.complies _ _)
  simpa only [magnitude,raw_total] using proof

end

end Timely

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
