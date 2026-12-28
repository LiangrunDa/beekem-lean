module

public import Proofs.BeeKEM.PPT.Frontier.FairBound

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace FairRows

open MeasureTheory
open Oracle.RandomBits (clipped)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q h r d : Nat → Nat}
    {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q}

def Fits {M : Nat} (Q k d : Nat) (t : Transcript (User M)) :=
  Common.clear Q (Common.all M) k t = true ∧ 2^(forced Q k t).card ≤ d

theorem hit {z k : Nat} (j : Fin (Phase.Private.count r z)) {t : Transcript (User (m z))}
    (re : Replayed t) (ok : Fits (q z) k (d z) t) :
    Lottery.Retry.Dense (d z) ((sampler m q r).probe z j k t) :=
  monotone (dense_forced j k t re ok.1) ok.2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def risk (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) : Residual.Amount :=
  fun z k ↦ mean fun j : Fin (Phase.Private.count r z) ↦
    let a := clipped q z k
    (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ Fits (q z) a (d z)
        (Last.front a (Joint.run a (protocol S hh m q z) (f z) (X j.val z) ω false))}

theorem low_le (z k : Nat) :
    magnitude (low d hh S f r X) z k ≤ magnitude (risk d hh S f r X) z k := by
  apply ENNReal.ofReal_le_ofReal
  have nonneg : 0 ≤ low d hh S f r X z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  rw [abs_of_nonneg nonneg]
  refine le_trans ?_ (le_abs_self _)
  apply Common.Sample.mean_le
  intro j
  refine measureReal_mono ?_
  intro ω miss fits
  exact miss (hit j (front_replayed _ _ _ _ _ _) fits)

end FairRows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
