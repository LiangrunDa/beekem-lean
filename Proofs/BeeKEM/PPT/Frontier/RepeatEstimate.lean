module

public import Proofs.BeeKEM.PPT.Frontier.RepeatMean
public import Proofs.BeeKEM.PPT.Frontier.RepeatProbe
public import Proofs.BeeKEM.PPT.Frontier.RepeatTape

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

open Layers Records MeasureTheory IdealSecret SingleChallenge Batch.Path
open Oracle.RandomBits (clipped_pos clipped_le)
open Lottery.Retry (mean)
variable {G : Layers.Plans m q (Varying.height q) L r} {C : Criteria m q r}

open Records.Digits
variable {d : Nat → Nat}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z)}
    {X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z)}

namespace Records.Digits

theorem estimate (p : Inputs S W m q r) (hk : HKR S W)
    (pos : ∀ z, 0 < d z)
    (Y : ∀ z, Fin (Phase.Private.count (tape m q r (Sampler.tries d)) z) →
      Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ z a tags, Game.QueryBound (X z a tags) (q z + 1))
    (cheap : Cheap S f X d)
    (agree : ∀ z a v, Y z (Extra.join r (Budget m q d) z (a,v)) = X z a) :
    Residual.Close (Family.cut q (Records.loss S f Y (samples m q r (Sampler.tries d))))
      (Family.cut q (Records.loss S f X (full m q r))) := by
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  have tiny : UniformSmall (fun z _ ↦ ENNReal.ofReal (1/(2:ℝ)^(z+1))) :=
    ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩
  have err := low.add tiny
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine ((err.add err).mul_poly (pq.add (PolyBound.const 1))).mono fun z k hpos ↦ ?_
  let j := clipped q z k
  dsimp only [Residual.magnitude, Family.cut]
  rw [sample_loss S f X (Sampler.tries d) Y agree]
  apply Records.mean_bound (Phase.Private.positive r z)
  intro a i
  have denseHere := affordable (Varying.positive q z) (S.K z) (S.e z) (f z) j i (X z a)
    (lim z a) (Nat.lt_succ_self _) (d z)
    (cheap z j (clipped_pos q z hpos) (clipped_le q z k) a i)
  have step := Groups.publicMiss_repeat (Varying.positive q z) (S.K z) (S.e z) (f z) j
    (X z a) i (S.S z) (probe (Varying.height q z) j i) (Nat.pow_pos (by decide))
    (pos z) (z+1) denseHere
  simp_rw [hit_iff] at step
  exact step

end Records.Digits

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
