module

public import Proofs.BeeKEM.Security.SelectLevelsVeilTotal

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

theorem no_short {m q h n : Nat} {P : Suite} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (S : Sources P Unit) (i : Slot q) (never : ∀ ids, NeverCompromise (A ids)) :
    diff (Groups.originalRate hh K e f k A S (fun _ ↦ PrefixClock.short k i)) = 0 := by
  have empty (b : Bool) :
      Endpoint.actual (generate m q h hh K e) f (fun x ↦ A (Derived.tags x))
        k (fun _ ↦ PrefixClock.short k i) b = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hit
    obtain ⟨_,x,s,leak,_⟩ := PrefixClock.short_iff.mp hit
    exact Common.no_snapshot (((generate m q h hh K e).derived f).game)
      (never (Derived.tags ω.1)) k (fun _ ↦ b) ω x s leak
  simp [diff,Groups.originalRate,empty]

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

theorem flex_never (T : FlexCase P bits m q)
    (never : ∀ z ids, NeverCompromise (flexPlayer T.player 0 z ids)) :
    UniformSmall (flexKI S hh T.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have nil (z k : Nat) : flexEvent hh S T (shortClock T.d) z k = 0 :=
    no_short _ _ _ _ _ (flexPlayer T.player 0 z) _ (T.d z).2.2.1 (never z)
  have close := flex_clock_close (hh := hh) pm pq room ok secure T
  rw [Phase.Private.flex_eq]
  simpa only [Residual.Close,nil,sub_zero] using close

theorem flex_quiet (T : FlexCase P bits m q) :
    UniformSmall (magnitude fun z k ↦ flexGap hh S T z k (Veil.quiet _)) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  refine flex_of_small T (quiet m) w
    (flex_never pm pq room ok secure (flex pq (quiet m) w T) ?_) pos
  intro z ids
  simp only [flex,flex_player]
  exact Veil.never _

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_never (A : RawCase P bits m q)
    (never : ∀ z, NeverCompromise (rawPlayer q A.player 0 z)) :
    UniformSmall (rawKI S hh A.player q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have nil (z k : Nat) : rawEvent hh S A (shortClock A.d) z k = 0 :=
    no_short _ _ _ _ _ (fun _ ↦ rawPlayer q A.player 0 z) _ (A.d z).2.2.1 (fun _ ↦ never z)
  have close := raw_clock_close (hh := hh) pm pq room ok secure extra A
  rw [Phase.Private.raw_eq]
  simpa only [Residual.Close,nil,sub_zero] using close

theorem raw_quiet (A : RawCase P bits m q) :
    UniformSmall (magnitude fun z k ↦ rawGap hh S A z k (Veil.quiet _)) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  refine raw_of_small A (quiet m) w
    (raw_never pm pq room ok secure extra (raw pq (quiet m) w A) ?_) pos
  intro z
  simp only [raw,raw_player]
  exact Veil.never _

end

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
