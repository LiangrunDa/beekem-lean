module

public import Proofs.BeeKEM.PPT.Frontier.HeightGuardFinal
public import Proofs.BeeKEM.PPT.Frontier.GaugeFinal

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

include room small

theorem HeightGuard.iff_ki (p : Inputs S W m q r) :
    FlexSecure hh S T ↔ UniformSmall (flexKI S hh T) := by
  refine ⟨fun ok ↦ ok.1,fun ki ↦ ?_⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := HeightGuard.flex S hh T (bounded p.size.members) (bounded p.size.queries) room small
  exact ⟨ki,rel,Phase.Private.flex_score S hh T ki rel⟩

include b hk se

include out in
theorem RawClient.secure_height (client : RawClient (channel S W m) q D) :
    RawSecure hh S D q := by
  have ki := client.ki (hh := hh) b hk se out room
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := HeightGuard.raw S hh D (bounded p.size.members) (bounded p.size.queries) room small
  exact ⟨ki,rel,Phase.Private.raw_score S hh D ki rel⟩

theorem FlexClient.height_of_public (client : FlexClient (channel S W m) W T)
    (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1)) :
    FlexSecure hh S T :=
  (HeightGuard.iff_ki room small p).mpr (client.ki_of_public b hk se room only)

theorem FlexClient.height_iff_score (client : FlexClient (channel S W m) W T)
    {t : PPT.Test} (eq : Gauge.Exact p T t) :
    FlexSecure hh S T ↔ Cslib.Crypto.Negligible (Gauge.score p t) :=
  (HeightGuard.iff_ki room small p).trans (client.ki_iff_score b hk se room eq)

theorem Machine.flex_height (a : Machine.Program) :
    ∃ t : PPT.Test, Cslib.Crypto.IsPPTTest t ∧
      Gauge.Exact p (Machine.tagged a (channel S W m) W q r) t ∧
      (FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
        Cslib.Crypto.Negligible (Gauge.score p t)) := by
  obtain ⟨t,fast,eq,iff⟩ := Machine.flex_ki (hh := hh) b hk se room a
  exact ⟨t,fast,eq,(HeightGuard.iff_ki room small p).trans iff⟩

include out in
theorem Machine.raw_height (a : Machine.Program) :
    RawSecure hh S (Machine.raw a (channel S W m) r) q :=
  (Machine.raw_client p.size.members (fun _ ↦ rfl) a q r).secure_height b hk se out room small

omit small in
include out in
theorem Machine.checked_height (correct : Negligible S.error)
    {check : RoundCheck} (time : RoundCheckTime check) (ok : RoundCheckCorrect S W check)
    (a : Machine.Program) : RawSecure hh S (Machine.raw a (channel S W m) r) q :=
  Machine.raw_height b hk se out room (honest p hk correct time ok) a

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
