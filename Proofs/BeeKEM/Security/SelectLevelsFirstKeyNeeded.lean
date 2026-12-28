module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyBest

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

namespace Distinct

theorem single_of_all {F : Values}
    (yes : ∀ (s : Schedule q) (a : Nat → Nat), (∀ z, a z ≤ q z+1) →
      Negligible (fun z ↦ ENNReal.ofReal |F z (s.win z) (a z)|)) : Single F q := by
  intro s j
  have hi := yes s (fun z ↦ (j z).val + 1) fun z ↦ (j z).isLt
  have lo := yes s (fun z ↦ (j z).val) fun z ↦ (j z).isLt.le
  apply (hi.add lo).mono
  intro z
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub _ _)

theorem transfer {F : Values} {t : Amount} (pq : PolyBound q) (each : Single F q)
    (start : WindowSmall q (fun z k ↦ F z k 0))
    (finish : ∀ z k, F z k (q z+1) = t z k)
    (cap : ∀ z k, t z k = t z (clipped q z k)) :
    UniformSmall (magnitude t) := by
  have bound := (window_iff q _).mpr (Single.close pq each)
  have close : Residual.Close t (fun z k ↦ F z (clipped q z k) 0) := by
    refine bound.mono fun z k _ ↦ ?_
    simp only [magnitude,finish]
    rw [cap z k]
  exact close.transfer ((window_iff q _).mpr start)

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

include pm pq ok pr

theorem flex_needed (all : Target.FlexTest hh S m q) (fast : FlexFast T) :
    Single (flexValue hh S T) q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  apply single_of_all
  intro w a cap
  have bound := (all.all pm ok.bits pq pr (tagged S.fill w a T)
    (flex_fast pq fast S.fill w a cap)).schedule w.win w.pos
  rw [Phase.Private.flex_eq] at bound
  simpa only [magnitude,flex_value] using bound

theorem raw_needed (all : Target.RawTest hh S m q) (fast : RawFast q A) :
    Single (rawValue hh S q A) q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  apply single_of_all
  intro w a cap
  have bound := (all.all pm ok.bits pq pr (original S.fill w a A)
    (raw_fast pq fast S.fill w a cap)).schedule w.win w.pos
  rw [Phase.Private.raw_eq] at bound
  simpa only [magnitude,raw_value] using bound

end Distinct

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
