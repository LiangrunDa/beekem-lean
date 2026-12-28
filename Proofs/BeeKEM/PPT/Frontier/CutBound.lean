module

public import Proofs.BeeKEM.PPT.Frontier.CutControl
public import Proofs.BeeKEM.PPT.Frontier.CutClient
public import Proofs.BeeKEM.PPT.Frontier.CutTelescope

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

noncomputable def scaled (q : Nat → Nat) (a : Bool → Residual.Amount) : Residual.Amount :=
  fun z k ↦ (half (q z) : ℝ) * (a true z k - a false z k)

theorem exchange {F : Curve m} {v : Residual.Amount} {a b : Bool → Residual.Amount}
    (pq : PolyBound q) (eq : ∀ c z k, 1 ≤ k → a c z k = splitSum q F c z k)
    (ok : ∀ c, Residual.Close (a c) (b c)) (close : Residual.Close v (increments q F)) :
    Residual.Close v (scaled q b) := by
  have sub : Residual.Close (fun z k ↦ a true z k - a false z k)
      (fun z k ↦ b true z k - b false z k) := by
    refine Pieces.add_small ?_ (ok true) (ok false).symm
    intro z k
    dsimp only
    ring
  have both : Residual.Close (scaled q a) (scaled q b) := scale_close (half_poly pq) sub
  refine close_trans close ?_
  refine UniformSmall.mono both fun z k pos ↦ ?_
  simp only [magnitude, scaled, eq _ z k pos, split_sum, le_refl]

def denied (m q : Nat → Nat) (e j : Nat) := neg (scan m q (trialsBase j) e)

noncomputable def rawLoss (e j f g : Nat) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (c : Bool) : Residual.Amount :=
  fun z k ↦ rawMiss f g S
    (raw S q c (EndClient.raw q (denied m q e j) D) (clipped q z k)) q z k

noncomputable def flexLoss (e j f g : Nat) (S : Setup P bits)
    (T : Tagged P bits m q σ r) (c : Bool) : Residual.Amount :=
  fun z k ↦ flexMiss f g S
    (flex S c (EndClient.flex (denied m q e j) T) (clipped q z k)) z k

end CutTape

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
