module

public import Proofs.BeeKEM.PPT.Frontier.FairPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open IdealSecret SingleChallenge Batch.Path MeasureTheory
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

namespace FairRows

variable {s d : Nat → Nat} {X Y : Nat → Derived.Actors P bits m q}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

noncomputable def low (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) : Residual.Amount :=
  fun z k ↦ Lottery.Retry.mean ((sampler m q r).sparse d hh S f X z k)

theorem repeated (pos : ∀ z, 0 < d z)
    (agree : ∀ z (j : Fin (Phase.Private.count r z)) (v : Fin (Phase.Private.count (Budget m q d) z)),
      Y (Extra.join r (Budget m q d) z (j,v)).val z = X j.val z) :
    UpTo (magnitude (Phase.Randomize.avg (Phase.Private.count (Extra.width r (Budget m q d)))
        (((sampler m q r).plan d pos).uncovered hh S f Y)))
      (magnitude (low d hh S f r X)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine ⟨(fun z _ ↦ ENNReal.ofReal (1/(2:ℝ)^(z+1))),
    ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩, fun z k _ ↦ ?_⟩
  have nonneg : 0 ≤ Phase.Randomize.avg (Phase.Private.count (Extra.width r (Budget m q d)))
      (((sampler m q r).plan d pos).uncovered hh S f Y) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  rw [magnitude,abs_of_nonneg nonneg]
  have le := (sampler m q r).average_le d hh S f X Y pos agree z k
  exact (ENNReal.ofReal_le_ofReal (le.trans (add_le_add_left (le_abs_self _) _))).trans
    ENNReal.ofReal_add_le

end FairRows

open FairRows

include b hk se

theorem FlexProtocol.last_up (exec : ∀ c, FlexProtocol p H (Last.tagOnly T) c)
    (time : ComputableInPolyTime L encUnary encUnary) :
    UpTo (flexKI S (Varying.positive q) T)
      (magnitude (Phase.Randomize.avg (Phase.Private.count r) (H.uncovered (Varying.positive q) S
        (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)))) := by
  have bound := audit_flex_up (bounded p.size.members) (bounded p.size.queries) H
    (bounded time) (Last.tagOnly T) (fun c ↦ ((exec c).work b time).gaps hk se)
  rw [Last.flex_ki, H.fold_last (Varying.positive q) S _ r
    (fun a ↦ flexPlayer (Last.tagOnly T a)) (flexPlayer T)
    (fun a j ↦ Actor.tagged_limit (fix (Last.tagOnly T a) j))
    (fun a j z ↦ funext fun t ↦ Last.fixed_flex a T j z t)] at bound
  exact bound

include out

theorem RawProtocol.last_up (exec : ∀ c, RawProtocol p H (Last.plainOnly q D) c)
    (time : ComputableInPolyTime L encUnary encUnary) :
    UpTo (rawKI S (Varying.positive q) D q)
      (magnitude (Phase.Randomize.avg (Phase.Private.count r) (H.uncovered (Varying.positive q) S
        (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q D j z)))) := by
  have bound := audit_raw_up (bounded p.size.members) (bounded p.size.queries) H
    (bounded time) (Last.plainOnly q D) (fun c ↦ ((exec c).work b time).gaps hk se out)
  rw [Last.raw_ki, H.fold_last (Varying.positive q) S _ r
    (fun a j z _ ↦ rawPlayer q (Last.plainOnly q D a) j z) (fun j z _ ↦ rawPlayer q D j z)
    (fun a j z _ ↦ Actor.originals_limit q (fix (Last.plainOnly q D a) j) z)
    (fun a j z ↦ funext fun _ ↦ Last.fixed_raw a D q j z)] at bound
  exact bound

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
