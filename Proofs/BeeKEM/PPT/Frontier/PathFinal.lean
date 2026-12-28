module

public import Proofs.BeeKEM.PPT.Frontier.PathControl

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

open Levels.Family.Disclosure.Reads
open Levels.Family.Disclosure.Reads.FrontierBound (cold tail exceptional)
open Oracle.RandomBits (clipped_pos clipped_le)
open Batch.Path (diff)
open Lottery.Retry (mean)
open Ranking (leftOut leftOut_iff fee_pos fee_time)
open Levels.Family.Attention (mass)

open HistoryClient Paths Training

include b hk se ph room small

theorem FlexClient.secure_of_rosters (client : FlexClient (channel S W m) W T)
    (ok : Rosters S true (flexActors (fun _ ↦ T)) false) :
    FlexSecure hh S T := by
  have lim := flex_bounded (fun _ ↦ T)
  have rules := ok.catalog lim lim (direct S true (flexActors (fun _ ↦ T)))
  exact client.secure_of_packed b hk se ph room small (rules.packed lim) rules.filled

theorem FlexClient.roster_iff (client : FlexClient (channel S W m) W T)
    (ok : Rosters S true (flexActors (fun _ ↦ T)) true)
    (keep : ∀ᶠ z in Filter.atTop, Paths.Keeps S.fill (flexActors (fun _ ↦ T)) z) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexSteps S T)) := by
  have rules := ok.catalog (flex_bounded (fun _ ↦ T)) (flex_bounded _) (Paths.flex_origin keep)
  exact Ranking.flex_at_iff ph room small p (client.path_close b hk se rules)

theorem FlexClient.secure_of_balance (client : FlexClient (channel S W m) W T)
    (ok : Rosters S true (flexActors (fun _ ↦ T)) true)
    (fair : ∀ᶠ z in Filter.atTop, TaggedBalance S.fill T z) :
    FlexSecure hh S T :=
  (client.roster_iff b hk se ph room small ok (fair.mono fun _ h ↦ Paths.flex_keeps h)).mpr
    (Paths.flex_zero fair)

theorem FlexClient.secure_of_actions (client : FlexClient (channel S W m) W T)
    (ok : Rosters S true (flexActors (fun _ ↦ T)) true)
    (keep : ∀ᶠ z in Filter.atTop, Paths.Keeps S.fill (flexActors (fun _ ↦ T)) z)
    (fair : SmallBias (TaggedActions S.fill T)) :
    FlexSecure hh S T :=
  (client.roster_iff b hk se ph room small ok keep).mpr
    (tagged_small (bounded p.size.queries) fair)

theorem FlexClient.secure_of_actions_nine (client : FlexClient (channel S W m) W T)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) (fair : SmallBias (TaggedActions S.fill T)) :
    FlexSecure hh S T :=
  (client.secret_iff_of_nine b hk se ph room small few).mpr
    (tagged_small (bounded p.size.queries) fair)

theorem FlexClient.secure_of_balance_nine (client : FlexClient (channel S W m) W T)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8)
    (fair : ∀ᶠ z in Filter.atTop, TaggedBalance S.fill T z) :
    FlexSecure hh S T :=
  (client.secret_iff_of_nine b hk se ph room small few).mpr (Paths.flex_zero fair)

include out

theorem RawClient.secure_of_rosters (client : RawClient (channel S W m) q D)
    (ok : Rosters S false (rawActors q (fun _ ↦ D)) false) :
    RawSecure hh S D q := by
  have lim := raw_bounded q (fun _ ↦ D)
  have rules := ok.catalog lim lim (direct S false (rawActors q (fun _ ↦ D)))
  exact client.secure_of_packed b hk se out ph room small (rules.packed lim) rules.filled

theorem RawClient.roster_iff (client : RawClient (channel S W m) q D)
    (ok : Rosters S false (rawActors q (fun _ ↦ D)) true)
    (keep : ∀ᶠ z in Filter.atTop, Paths.Keeps S.fill (rawActors q (fun _ ↦ D)) z) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (rawSteps S D q)) := by
  have rules := ok.catalog (raw_bounded q (fun _ ↦ D)) (raw_bounded q _) (Paths.raw_origin keep)
  exact Ranking.raw_at_iff ph room small p (client.path_close b hk se out rules)

theorem RawClient.secure_of_balance (client : RawClient (channel S W m) q D)
    (ok : Rosters S false (rawActors q (fun _ ↦ D)) true)
    (fair : ∀ᶠ z in Filter.atTop, PlainBalance S.fill D q z) :
    RawSecure hh S D q :=
  (client.roster_iff b hk se out ph room small ok (fair.mono fun _ h ↦ Paths.raw_keeps h)).mpr
    (Paths.raw_zero fair)

theorem RawClient.secure_of_actions (client : RawClient (channel S W m) q D)
    (ok : Rosters S false (rawActors q (fun _ ↦ D)) true)
    (keep : ∀ᶠ z in Filter.atTop, Paths.Keeps S.fill (rawActors q (fun _ ↦ D)) z)
    (fair : SmallBias (PlainActions S.fill D q)) :
    RawSecure hh S D q :=
  (client.roster_iff b hk se out ph room small ok keep).mpr
    (plain_small (bounded p.size.queries) fair)

theorem RawClient.secure_of_actions_nine (client : RawClient (channel S W m) q D)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) (fair : SmallBias (PlainActions S.fill D q)) :
    RawSecure hh S D q :=
  (client.secret_iff_of_nine b hk se out ph room small few).mpr
    (plain_small (bounded p.size.queries) fair)

theorem RawClient.secure_of_balance_nine (client : RawClient (channel S W m) q D)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8)
    (fair : ∀ᶠ z in Filter.atTop, PlainBalance S.fill D q z) :
    RawSecure hh S D q :=
  (client.secret_iff_of_nine b hk se out ph room small few).mpr (Paths.raw_zero fair)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
