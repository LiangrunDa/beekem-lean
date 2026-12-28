module

public import Proofs.BeeKEM.PPT.Frontier.FocusTape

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

noncomputable def rawRemainder (H : Book m q L w) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) : Residual.Amount :=
  H.residual (Varying.positive q) S (fun _ ↦ Data.unchanged) (focusWidth bits q r)
    (fun a j z _ ↦ rawPlayer q (Single.raw q D a) j z)

noncomputable def flexRemainder (H : Book m q L w) (S : Setup P bits)
    (T : Tagged P bits m q σ r) : Residual.Amount :=
  H.residual (Varying.positive q) S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (focusWidth bits q r) (fun a ↦ flexPlayer (Single.flex T a))

noncomputable def compensate (q : Nat → Nat) (f : Residual.Amount) : Residual.Amount :=
  fun z k ↦ (half (q z) : ℝ) * f z k

include b hk se

theorem FlexProtocol.focus (exec : FlexProtocol (focusInputs p) H (Single.flex T) false)
    (time : ComputableInPolyTime L encUnary encUnary) :
    Residual.Close (totalFlex (Varying.positive q) S T) (compensate q (flexRemainder H S T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have gaps := (exec.work (focusBoxes b) time).gaps hk se
  have bound := Common.scale pq (Varying.poly_height pq) (bounded time)
    (audit_flex_small pm pq H (Single.flex T) false gaps)
    (H.flex_account (Varying.positive q) S (Single.flex T) (fun _ ↦ Nat.lt_succ_self _))
  have eq : totalFlex (Varying.positive q) S T = compensate q (fun z k ↦
      totalFlex (Varying.positive q) S (Single.flex T (clipped q z k)) z k) := by
    funext z k
    rw [Single.flex_total]
    simp only [compensate, totalFlex, Phase.Randomize.avg, Residual.flexTotal,
      flexPlayer, Actor.tagged, fix, Single.flex_cap]
  rw [eq]
  exact scale_close (half_poly pq) bound

include out

theorem RawProtocol.focus (exec : RawProtocol (focusInputs p) H (Single.raw q D) false)
    (time : ComputableInPolyTime L encUnary encUnary) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (compensate q (rawRemainder H S D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have gaps := (exec.work (focusBoxes b) time).gaps hk se out
  have bound := Common.scale pq (Varying.poly_height pq) (bounded time)
    (audit_raw_small pm pq H (Single.raw q D) false gaps)
    (H.raw_account (Varying.positive q) S (Single.raw q D) (fun _ ↦ Nat.lt_succ_self _))
  have eq : totalRaw m q (Varying.height q) (Varying.positive q) S D =
      compensate q (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q)
        S (Single.raw q D (clipped q z k)) z k) := by
    funext z k
    rw [Single.raw_total]
    simp only [compensate, totalRaw, Phase.Randomize.avg, Residual.rawTotal,
      rawPlayer, Actor.originals, fix, Single.raw_cap]
  rw [eq]
  exact scale_close (half_poly pq) bound

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
