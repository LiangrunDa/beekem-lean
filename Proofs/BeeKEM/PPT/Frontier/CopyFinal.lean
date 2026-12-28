module

public import Proofs.BeeKEM.PPT.Frontier.CopyDistance
public import Proofs.BeeKEM.PPT.Frontier.CopyEndpoints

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

namespace Copies

theorem close (b : Boxes p) (out : Root S W) (client : RawClient (channel S W m) q D) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (totalRaw m q (Varying.height q) (Varying.positive q) S (independent S q D)) := by
  refine ((distance b out client true).add (distance b out client false)).mono fun z k _ ↦ ?_
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [EndClient.raw_clip (Varying.positive q) S D q z k,
    EndClient.raw_clip (Varying.positive q) S (independent S q D) q z k,
    total, total, sub_sub_sub_comm]
  simp only [start,finish]
  exact abs_sub _ _

end Copies

include b hk se out ph room small

theorem RawClient.secure (client : RawClient (channel S W m) q D) :
    RawSecure hh S D q := by
  let p' : Inputs S W m q (Extra.width r (Training.width S m q)) :=
    ⟨{p.size with privateBits := unary_add' p.size.privateBits (Training.width_time p)},
      p.program,p.good,p.coin⟩
  let b' : Boxes p' := ⟨b.encrypt,b.time,b.ok⟩
  have safe := (Copies.independent_client p client).secure_of_public b' hk se out
    (hh := hh) ph room small (fun _ _ ↦ Copies.only _ _ _)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := safe.1
  rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (Copies.independent S q D), Phase.Private.raw_eq] at ki
  exact (Ranking.raw_at_iff ph room small p (Copies.close b out client)).mpr ki

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
