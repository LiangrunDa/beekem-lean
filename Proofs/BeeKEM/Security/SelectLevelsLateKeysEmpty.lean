module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysFamily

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

theorem no_short {m q h n : Nat} {P : Suite} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (S : Sources P Unit) (i : Slot q) (good : ∀ ids, LateKeys.Complies (LateKeys.allow k i) (A ids)) :
    diff (Groups.originalRate hh K e f k A S (fun _ ↦ PrefixClock.short k i)) = 0 := by
  have empty (b : Bool) :
      Endpoint.actual (generate m q h hh K e) f (fun x ↦ A (Derived.tags x))
        k (fun _ ↦ PrefixClock.short k i) b = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hit
    obtain ⟨_,x,s,leak,lt⟩ := PrefixClock.short_iff.mp hit
    exact lt.not_ge (LateKeys.clear (generate m q h hh K e) f k ω (fun _ ↦ b) i
      (good (Derived.tags ω.1)) x s leak)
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

theorem flex_complies (T : FlexCase P bits m q) (w : Schedule q)
    (good : ∀ z ids, LateKeys.Complies (plan T.d w z) (flexPlayer T.player 0 z ids)) :
    Negligible (fun z ↦ ENNReal.ofReal |totalFlex hh S T.player z (w.win z)|) := by
  have nil (z : Nat) : flexEvent hh S T (shortClock T.d) z (w.win z) = 0 :=
    no_short _ _ _ _ _ (flexPlayer T.player 0 z) _ (T.d z).2.2.1 (good z)
  have clip (z : Nat) : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  have close := flex_clock_close (hh := hh) pm pq room ok secure T
  unfold Residual.Close at close
  simpa only [magnitude,clip,nil,sub_zero] using close.schedule w.win w.pos

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_complies (A : RawCase P bits m q) (w : Schedule q)
    (good : ∀ z, LateKeys.Complies (plan A.d w z) (rawPlayer q A.player 0 z)) :
    Negligible (fun z ↦ ENNReal.ofReal |totalRaw m q h hh S A.player z (w.win z)|) := by
  have nil (z : Nat) : rawEvent hh S A (shortClock A.d) z (w.win z) = 0 :=
    no_short _ _ _ _ _ (fun _ ↦ rawPlayer q A.player 0 z) _ (A.d z).2.2.1 (fun _ ↦ good z)
  have clip (z : Nat) : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  have close := raw_clock_close (hh := hh) pm pq room ok secure extra A
  unfold Residual.Close at close
  simpa only [magnitude,clip,nil,sub_zero] using close.schedule w.win w.pos

end

end Timely

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
