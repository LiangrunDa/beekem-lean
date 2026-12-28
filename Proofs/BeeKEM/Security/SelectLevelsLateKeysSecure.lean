module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysSizeRate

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

theorem lift_small (q : Nat → Nat) {x y : Amount} (bound : WindowSmall q x)
    (eq : ∀ z k, x z k = y z k) (cap : ∀ z k, y z k = y z (clipped q z k)) :
    UniformSmall (magnitude y) := by
  refine ((window_iff q x).mpr bound).mono fun z k _ ↦ ?_
  change ENNReal.ofReal |y z k| ≤ ENNReal.ofReal |x z (clipped q z k)|
  rw [eq,← cap]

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

theorem flex_ki (T : FlexCase P bits m q)
    (good : ∀ z ids, LateKeys.Respects ((T.d z).2.2.1.val+1) (flexPlayer T.player 0 z ids)) :
    UniformSmall (flexKI S hh T.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq]
  refine lift_small q (flex_base (hh := hh) pq pm room ok secure T) ?_
    (Disclosure.flex_capped hh S T.player)
  intro z k
  unfold flexBase totalFlex
  rw [one_tape,Residual.flexTotal,LateKeys.flex_size_rate]
  have eq (ids : Slot (q z) → (P z).PK) := good z ids (S.fill z)
  simp only [eq]

include ph small in
theorem flex_local (T : FlexCase P bits m q)
    (check : ∀ z ids, LateKeys.Local ((fix T.player 0 z) ids).value (q z+1)
      ((T.d z).2.2.1.val+1)) :
    FlexSecure hh S T.player :=
  flex_of_height hh hh S room room pm pq ph small T.player
    (flex_ki pm pq room ok secure T (fun z ids ↦ (check z ids).respects))

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_ki (A : RawCase P bits m q)
    (good : ∀ z, LateKeys.Respects ((A.d z).2.2.1.val+1) (rawPlayer q A.player 0 z)) :
    UniformSmall (rawKI S hh A.player q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq]
  refine lift_small q (raw_base (hh := hh) pq pm room ok secure extra A) ?_
    (Disclosure.raw_capped hh S A.player)
  intro z k
  unfold rawBase totalRaw
  rw [one_tape,Residual.rawTotal,LateKeys.raw_size_rate]
  rw [good z (S.fill z)]

include ph small in
theorem raw_local (A : RawCase P bits m q)
    (check : ∀ z, LateKeys.Local (fix A.player 0 z) (q z+1) ((A.d z).2.2.1.val+1)) :
    RawSecure hh S A.player q :=
  raw_of_height hh hh S room room pm pq ph small A.player
    (raw_ki pm pq room ok secure extra A (fun z ↦ (check z).respects))

end

end Timely

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
