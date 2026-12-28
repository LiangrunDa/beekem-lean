module

public import Proofs.BeeKEM.PPT.Frontier.PolarEndpoint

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

open Records.Digits (full)
open After (OnAccept missed)

open Levels.Online

variable {d : Nat}

include b hk se room small

theorem FlexClient.order_iff (client : FlexClient (channel S W m) W T) (d : Nat) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (Polar.rest S T d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room small p,
    flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq]
  exact (Polar.close b hk se client d).iff_small

theorem FlexClient.orders_iff (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ ∀ e, ∃ d, Accuracy e (magnitude (Polar.rest S T d)) := by
  constructor
  · exact fun yes e ↦ ⟨0,((client.order_iff b hk se room small 0).mp yes).accuracy e⟩
  intro ok
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room small p,
    flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq]
  refine UniformSmall.iff_accuracy.mpr fun e ↦ ?_
  obtain ⟨d,est⟩ := ok (e+1)
  have near := Polar.close b hk se client d
  refine ((near.accuracy (e+1)).add est).mono fun z k _ ↦ ?_
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le
    (totalFlex (Varying.positive q) S T z k - Polar.rest S T d z k) (Polar.rest S T d z k)

theorem Machine.orders_iff (a : Machine.Program) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      ∀ e, ∃ d, Accuracy e (magnitude
        (Polar.rest S (Machine.tagged a (channel S W m) W q r) d)) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).orders_iff
    b hk se room small

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
