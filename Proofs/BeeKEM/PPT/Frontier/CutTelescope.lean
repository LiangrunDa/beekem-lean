module

public import Proofs.BeeKEM.PPT.Frontier.CutPlayer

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

open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Pieces
open Inspect (skipMirror skipMirror_fast)

variable {d : Nat → Nat} {e : Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

open Levels.Family.Disclosure
open Oracle.RandomBits (clipped_le clipped_pos)

open Lottery.Retry (mean)
open Phase.Learning
open Levels.Family.Disclosure

namespace CutTape

theorem average_shift (f : Nat → ℝ) (Q : Nat) :
    (half Q : ℝ) * ((mean fun a : Fin (half Q) ↦ f (min (a.val+1) (Q+1))) -
      (mean fun a : Fin (half Q) ↦ f (min a.val (Q+1)))) =
      f (Q+1) - f 0 := by
  have ge := Sampler.Bucket.up Q
  have ne : (half Q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt ge)
  rw [BatchFit.Prune.Filtered.mean_subtract, Lottery.Retry.mean, mul_div_cancel₀ _ ne]
  let g := fun i ↦ f (min i (Q+1))
  have tel := Finset.sum_range_sub g (half Q)
  rw [Finset.sum_range] at tel
  simpa only [g,min_eq_left (Nat.zero_le _),min_eq_right ge] using tel

noncomputable def splitSum (q : Nat → Nat) (F : Curve m) (c : Bool) (z k : Nat) :=
  mean fun i : Fin (half (q z)) ↦
    atRow F z (clipped q z k) (min (i.val + c.toNat) (q z+1)) 0

theorem split_sum (q : Nat → Nat) (F : Curve m) (z k : Nat) :
    (half (q z) : ℝ) * (splitSum q F true z k - splitSum q F false z k) =
      increments q F z k := by
  rw [increments, Disclosure.telescope]
  exact average_shift (fun i ↦ atRow F z (clipped q z k) i 0) (q z)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (S : Setup P bits)

theorem flex_total (c : Bool) (U : Nat → Tagged P bits m q σ r) (z k : Nat) (pos : 1 ≤ k) :
    totalFlex hh S (flex S c U (clipped q z k)) z k =
      splitSum q (fun z a ↦ PublicKeys.flexValue hh S (U a) z a) c z k := by
  rw [flex,flex_mix]
  unfold splitSum
  exact congrArg mean (funext fun d ↦ flex_at hh S _ z k (d.val+c.toNat) pos)

theorem raw_total (q : Nat → Nat) (c : Bool) (B : Nat → Phase.Private.Original P bits m σ r)
    (z k : Nat) (pos : 1 ≤ k) :
    totalRaw m q h hh S (raw S q c B (clipped q z k)) z k =
      splitSum q (fun z a ↦ PublicKeys.rawValue hh S q (B a) z a) c z k := by
  rw [raw,raw_mix]
  unfold splitSum
  exact congrArg mean (funext fun d ↦ raw_at hh S q _ z k (d.val+c.toNat) pos)

end CutTape

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
