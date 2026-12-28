module

public import Proofs.BeeKEM.PPT.Frontier.GaugeMeasure
public import Proofs.BeeKEM.PPT.Frontier.JudgeView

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

open Oracle.RandomBits (clipped_pos clipped_le)
open Gauge (score Exact change)

include b hk se

theorem FlexClient.independent_ki (client : FlexClient (channel S W m) W T) :
    UniformSmall (flexKI S (Varying.positive q) (Tally.independent S q T)) := by
  let p' : Inputs S W m q (Extra.width r (Training.width S m q)) :=
    ⟨{p.size with privateBits := unary_add' p.size.privateBits (Training.width_time p)},
      p.program,p.good,p.coin⟩
  let b' : Boxes p' := ⟨b.encrypt,b.time,b.ok⟩
  exact (Tally.independent_client p client).ki_of_public b' hk se
    (fun _ ↦ Nat.le_succ _) (fun _ _ _ ↦ Copies.only _ _ _)

theorem FlexClient.close_change (client : FlexClient (channel S W m) W T) :
    Residual.Close (totalFlex (Varying.positive q) S T) (Family.cut q (change S T)) := by
  have ki := client.independent_ki b hk se
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq] at ki
  refine ki.mono fun z k _ ↦ ?_
  simp only [magnitude,Family.cut,change]
  rw [EndClient.flex_clip (Varying.positive q) S T z k,
      EndClient.flex_clip (Varying.positive q) S (Tally.independent S q T) z k,sub_sub_cancel]

include room

theorem FlexClient.ki_iff_score (client : FlexClient (channel S W m) W T)
    {t : PPT.Test} (eq : Exact p T t) :
    UniformSmall (flexKI S hh T) ↔ Cslib.Crypto.Negligible (score p t) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T,
    Phase.Private.flex_eq,eq.iff_small]
  exact (client.close_change b hk se).iff_small

include out in
theorem Machine.raw_ki (a : Machine.Program) :
    UniformSmall (rawKI S hh (Machine.raw a (channel S W m) r) q) :=
  (Machine.raw_client p.size.members (fun _ ↦ rfl) a q r).ki b hk se out room

theorem Machine.flex_ki (a : Machine.Program) :
    ∃ t : PPT.Test, Cslib.Crypto.IsPPTTest t ∧
      Exact p (Machine.tagged a (channel S W m) W q r) t ∧
      (UniformSmall (flexKI S hh (Machine.tagged a (channel S W m) W q r)) ↔
        Cslib.Crypto.Negligible (score p t)) := by
  have ok := Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r
  obtain ⟨t,fast,eq⟩ := Gauge.build b ok
  exact ⟨t,fast,eq,ok.ki_iff_score b hk se room eq⟩

include ph small

theorem FlexClient.secure_iff_score (client : FlexClient (channel S W m) W T)
    {t : PPT.Test} (eq : Exact p T t) :
    FlexSecure hh S T ↔ Cslib.Crypto.Negligible (score p t) :=
  (Ranking.flex_at_iff ph room small p (client.close_change b hk se)).trans eq.iff_small.symm

theorem Machine.flex_score (a : Machine.Program) :
    ∃ t : PPT.Test, Cslib.Crypto.IsPPTTest t ∧
      Exact p (Machine.tagged a (channel S W m) W q r) t ∧
      (FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
        Cslib.Crypto.Negligible (score p t)) := by
  have ok := Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r
  obtain ⟨t,fast,eq⟩ := Gauge.build b ok
  exact ⟨t,fast,eq,ok.secure_iff_score b hk se ph room small eq⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
