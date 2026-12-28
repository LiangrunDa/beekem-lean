module

public import Proofs.BeeKEM.PPT.Frontier.EndSecurity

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

include b hk se ph room small

theorem FlexClient.denied_accuracy (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ ∀ i, ∃ e, Accuracy i (magnitude (flexDenied (trialsBase e) S T)) := by
  constructor
  · intro secure i
    refine ⟨0,?_⟩
    exact UniformSmall.iff_accuracy.mp
      ((client.denied_iff b hk se ph room small (base_pos 0) (base_time 0)).mp secure) i
  intro approx
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  apply UpTo.all
  intro i
  obtain ⟨e,good⟩ := approx i
  exact ⟨_,good,up_to_of_close (client.denied_close b hk se (base_pos e) (base_time e))⟩

include out

theorem RawClient.denied_accuracy (client : RawClient (channel S W m) q D) :
    RawSecure hh S D q ↔ ∀ i, ∃ e, Accuracy i (magnitude (rawDenied (trialsBase e) S D q)) := by
  constructor
  · intro secure i
    refine ⟨0,?_⟩
    exact UniformSmall.iff_accuracy.mp
      ((client.denied_iff b hk se out ph room small (base_pos 0) (base_time 0)).mp secure) i
  intro approx
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  apply UpTo.all
  intro i
  obtain ⟨e,good⟩ := approx i
  exact ⟨_,good,up_to_of_close (client.denied_close b hk se out (base_pos e) (base_time e))⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
