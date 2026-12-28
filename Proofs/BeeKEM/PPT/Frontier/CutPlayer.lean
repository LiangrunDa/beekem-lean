module

public import Proofs.BeeKEM.PPT.Frontier.CutMix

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

def untilAt (m q : Nat → Nat) (a n : Nat) : Policy m where
  plan z := Veil.row _ ((PPT.window q a).win z) (min n (q z+1)) 0
  cheap := by
    refine ⟨_,PolyBound.const (max 1 a + 5),fun z ↦ Veil.row_paid ?_ (Nat.zero_le _)⟩
    exact min_le_left _ _

def rawAt (S : Setup P bits) (q : Nat → Nat)
    (D : Phase.Private.Original P bits m σ r) (a n : Nat) :=
  Disclosure.original (untilAt m q a n) (PPT.window q a).win
    (PublicKeys.original S.fill (PPT.window q a) D)

def flexAt (S : Setup P bits) (T : Tagged P bits m q σ r) (a n : Nat) :=
  Disclosure.tagged (untilAt m q a n) (PPT.window q a).win
    (PublicKeys.tagged S.fill (PPT.window q a) T)

def raw (S : Setup P bits) (q : Nat → Nat) (c : Bool)
    (B : Nat → Phase.Private.Original P bits m σ r) (a : Nat) :=
  mix q fun d ↦ rawAt S q (B a) a (d+c.toNat)

def flex (S : Setup P bits) (c : Bool)
    (U : Nat → Tagged P bits m q σ r) (a : Nat) :=
  mix q fun d ↦ flexAt S (U a) a (d+c.toNat)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_at (T : Tagged P bits m q σ r) (z k n : Nat) (pos : 1 ≤ k) :
    totalFlex hh S (flexAt S T (clipped q z k) n) z k =
      atRow (PublicKeys.flexValue hh S T) z (clipped q z k) (min n (q z+1)) 0 := by
  rw [Disclosure.flex_capped hh S (flexAt S T (clipped q z k) n) z k]
  let w := PPT.window q (clipped q z k)
  let u := untilAt m q (clipped q z k) n
  have eq := (Disclosure.flex_curve hh S (PublicKeys.tagged S.fill w T)
    w.win z u).trans (PublicKeys.flex_value hh S T w z (u.plan z))
  simp only [u, untilAt, w, PPT.window_clipped q z k pos] at eq
  exact eq

theorem raw_at (q : Nat → Nat) (D : Phase.Private.Original P bits m σ r)
    (z k n : Nat) (pos : 1 ≤ k) :
    totalRaw m q h hh S (rawAt S q D (clipped q z k) n) z k =
      atRow (PublicKeys.rawValue hh S q D) z (clipped q z k) (min n (q z+1)) 0 := by
  rw [Disclosure.raw_capped (q := q) hh S (rawAt S q D (clipped q z k) n) z k]
  let w := PPT.window q (clipped q z k)
  let u := untilAt m q (clipped q z k) n
  have eq := (Disclosure.raw_curve (q := q) hh S (PublicKeys.original S.fill w D)
    w.win z u).trans (PublicKeys.raw_value hh S D w z (u.plan z))
  simp only [u, untilAt, w, PPT.window_clipped q z k pos] at eq
  exact eq

end CutTape

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
