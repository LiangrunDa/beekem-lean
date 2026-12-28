module

public import Proofs.BeeKEM.PPT.Frontier.LitPair
public import Proofs.BeeKEM.PPT.Frontier.LitTraffic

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

open HistoryClient
open FrontierBound (risk)
open IdealSecret SingleChallenge Batch.Path
variable {d : Nat → Nat}

private theorem zero_steps {X : Residual.Amount} (eq : ∀ z k, 1 ≤ k → X z k = 0) :
    UniformSmall (magnitude X) := by
  refine UniformSmall.iff_accuracy.mpr fun _ ↦ ⟨0,fun z _ k pos ↦ ?_⟩
  simp only [magnitude,eq z k pos,abs_zero,ENNReal.ofReal_zero,mul_zero,zero_le_one]

include b hk se ph room small

theorem FlexClient.history_iff (client : FlexClient (channel S W m) W T)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (fun z k ↦ flexSteps S T z k + flexRest S T d z k)) :=
  Ranking.flex_at_iff ph room small p (flex_pair b hk se client pos time)

theorem FlexClient.secret_iff (client : FlexClient (channel S W m) W T) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (flexLaw S T) (risk m q e))) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexSteps S T)) :=
  Ranking.flex_at_iff ph room small p (flex_change b hk se client low few)

theorem FlexClient.secret_iff_of_nine (client : FlexClient (channel S W m) W T)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexSteps S T)) :=
  client.secret_iff b hk se ph room small le_rfl (Ranking.nine_mass_eventually _ few)

theorem FlexClient.secure_of_nine (client : FlexClient (channel S W m) W T)
    (ok : VisibleRoute.Secret.FlexStable S.fill T) (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    FlexSecure hh S T :=
  (client.secret_iff_of_nine b hk se ph room small few).mpr (zero_steps (flex_flat ok))

theorem FlexClient.secure_of_traffic (client : FlexClient (channel S W m) W T)
    (ok : VisibleRoute.Secret.FlexStable S.fill T) {d : Nat} (low : 3 ≤ d)
    (good : ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (Varying.height q z) (Varying.positive q z)
          (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
          (fun x ↦ flexPlayer T j.val z (Derived.tags x)) k bit ω
        Wallet.check (q z) d k t) :
    FlexSecure hh S T :=
  (client.secret_iff b hk se ph room small low (flex_traffic S T ok low good)).mpr
    (zero_steps (flex_flat ok))

include out

theorem RawClient.history_iff (client : RawClient (channel S W m) q D)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    RawSecure hh S D q ↔ UniformSmall (magnitude
      (fun z k ↦ rawSteps S D q z k + rawRest S D q d z k)) :=
  Ranking.raw_at_iff ph room small p (raw_pair b hk se out client pos time)

theorem RawClient.secret_iff (client : RawClient (channel S W m) q D) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (rawLaw S D q) (risk m q e))) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (rawSteps S D q)) :=
  Ranking.raw_at_iff ph room small p (raw_change b hk se out client low few)

theorem RawClient.secret_iff_of_nine (client : RawClient (channel S W m) q D)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (rawSteps S D q)) :=
  client.secret_iff b hk se out ph room small le_rfl (Ranking.nine_mass_eventually _ few)

theorem RawClient.secure_of_nine (client : RawClient (channel S W m) q D)
    (ok : VisibleRoute.Secret.RawStable S.fill q D) (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    RawSecure hh S D q :=
  (client.secret_iff_of_nine b hk se out ph room small few).mpr (zero_steps (raw_flat ok))

theorem RawClient.secure_of_traffic (client : RawClient (channel S W m) q D)
    (ok : VisibleRoute.Secret.RawStable S.fill q D) {d : Nat} (low : 3 ≤ d)
    (good : ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (Varying.height q z) (Varying.positive q z)
          (S.K z) (S.e z)) Data.unchanged (fun _ ↦ rawPlayer q D j.val z) k bit ω
        Wallet.check (q z) d k t) :
    RawSecure hh S D q :=
  (client.secret_iff b hk se out ph room small low (raw_traffic S D q ok low good)).mpr
    (zero_steps (raw_flat ok))
end Proofs.BeeKEM.Security.PPT.Frontier.Fields
