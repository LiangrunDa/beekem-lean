module

public import Proofs.BeeKEM.PPT.Frontier.CutTape
public import Proofs.BeeKEM.PPT.Frontier.PartialFinal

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

def mix (q : Nat → Nat) {X : Nat → Type} (J : Nat → DrawCode r X) :
    DrawCode (width q r) X := fun z t ↦ J (position t) z (first t)

theorem mix_fix {X : Nat → Type} (J : Nat → DrawCode r X)
    (z : Nat) (i : Fin (Phase.Private.count r z)) (v : Fin (Phase.Private.count (extra q) z)) :
    fix (mix q J) (Extra.join r (extra q) z (i,v)).val z = fix (J v.val) i.val z := by
  rw [fix_eq,fix_eq]
  simp only [mix,first,position,Extra.unpack_join]

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_mix (U : Nat → Tagged P bits m q σ r) (z k : Nat) :
    totalFlex hh S (mix q U) z k =
      mean fun i : Fin (half (q z)) ↦ totalFlex hh S (U i.val) z k := by
  unfold totalFlex Phase.Randomize.avg Residual.flexTotal width
  rw [Extra.split]
  simp only [flexPlayer,Actor.tagged,mix_fix]
  exact mean_switch _

theorem raw_mix (q : Nat → Nat) (B : Nat → Phase.Private.Original P bits m σ r) (z k : Nat) :
    totalRaw m q h hh S (mix q B) z k =
      mean fun i : Fin (half (q z)) ↦ totalRaw m q h hh S (B i.val) z k := by
  unfold totalRaw Phase.Randomize.avg Residual.rawTotal width
  rw [Extra.split]
  simp only [rawPlayer,Actor.originals,mix_fix]
  exact mean_switch _

end CutTape

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
