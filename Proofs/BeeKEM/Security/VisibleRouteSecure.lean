module

public import Proofs.BeeKEM.Security.FrontierEstimate
public import Proofs.BeeKEM.Security.VisibleRouteBefore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

open FrontierBound

namespace Wallet

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open ByRequest.Static

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)

theorem together {x y : Amount} (one : UniformSmall (magnitude x))
    (two : UniformSmall (magnitude y)) : Residual.Close x y := by
  refine (one.add two).mono fun z k _ ↦ ?_
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub _ _)

theorem no_cold {t : Transcript (User (m z))} (vis : TracePlan.Visible t) :
    ¬ FrontierBound.cold m q z k t := fun ⟨i,_,bad⟩ ↦ vis.not_unseen i bad

section

theorem flex_clear : UniformSmall (mass q (Many.flexWeights hh S (VisibleRoute.flex T)) (FrontierBound.cold m q)) := by
  apply empty_mass
  intro z k _ _
  apply Many.flex_zero (VisibleRoute.flex T)
  intro j b ω
  apply no_cold
  simp only [VisibleRoute.flex_player,VisibleRoute.endpoint]
  exact VisibleRoute.visible _

include pm pq room ph small in
theorem flex_total_iff : FlexSecure hh S T ↔ UniformSmall (magnitude (totalFlex hh S T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← Phase.Private.flex_eq]
  exact ⟨And.left,Transfer.Supported.flex_finish pm pq room ph small⟩

variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include pm pq room ok pr ph small sec

theorem flex_secure (ready : FlexFast T) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.flexWeights hh S (VisibleRoute.flex T)) (risk m q d))) :
    FlexSecure hh S (VisibleRoute.flex T) := by
  apply (FrontierBound.flex_iff pm pq room ok pr ph small sec
    (VisibleRoute.flex_fast pq ready) d₀ few).mpr
  exact (flex_clear (hh := hh) (S := S) (T := T)).mono
    fun z k _ ↦ Many.flex_le hh S (VisibleRoute.flex T) (FrontierBound.cold m q) z (clipped q z k)

theorem flex_change (ready : FlexFast T) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.flexWeights hh S (VisibleRoute.flex T)) (risk m q d))) :
    FlexSecure hh S T ↔
      Residual.Close (totalFlex hh S T) (totalFlex hh S (VisibleRoute.flex T)) := by
  have clean := (flex_total_iff pm pq room ph small).mp
    (flex_secure pm pq room ok pr ph small sec ready d₀ few)
  rw [flex_total_iff pm pq room ph small]
  exact ⟨fun yes ↦ together yes clean,fun near ↦ near.transfer clean⟩

theorem flex_stable (ready : FlexFast T) (ok' : VisibleRoute.FlexStable T) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.flexWeights hh S (VisibleRoute.flex T)) (risk m q d))) :
    FlexSecure hh S T := by
  rw [flex_total_iff pm pq room ph small,← VisibleRoute.flex_total hh S ok']
  exact (flex_total_iff pm pq room ph small).mp (flex_secure pm pq room ok pr ph small sec ready d₀ few)

theorem flex_nine (ready : FlexFast T) (ok' : VisibleRoute.FlexStable T)
    (few : ∀ z, q z ≤ 8) : FlexSecure hh S T :=
  flex_stable pm pq room ok pr ph small sec ready ok' le_rfl (nine_mass _ few)

end

section

theorem raw_clear : UniformSmall (mass q (Many.rawWeights hh S (VisibleRoute.raw A) q) (FrontierBound.cold m q)) := by
  apply empty_mass
  intro z k _ _
  apply Many.raw_zero (VisibleRoute.raw A) q
  intro j b ω
  apply no_cold
  simp only [VisibleRoute.raw_player,VisibleRoute.endpoint]
  exact VisibleRoute.visible _

include pm pq room ph small in
theorem raw_total_iff : RawSecure hh S A q ↔ UniformSmall (magnitude (totalRaw m q h hh S A)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← Phase.Private.raw_eq]
  exact ⟨And.left,Transfer.Supported.raw_finish pm pq room ph small⟩

variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include pm pq room ok pr ph small sec out

theorem raw_secure (ready : RawFast q A) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.rawWeights hh S (VisibleRoute.raw A) q) (risk m q d))) :
    RawSecure hh S (VisibleRoute.raw A) q := by
  apply (FrontierBound.raw_iff pm pq room ok pr ph small sec out
    (VisibleRoute.raw_fast pq ready) d₀ few).mpr
  exact (raw_clear (hh := hh) (S := S) (A := A) (q := q)).mono
    fun z k _ ↦ Many.raw_le hh S (VisibleRoute.raw A) q (FrontierBound.cold m q) z (clipped q z k)

theorem raw_change (ready : RawFast q A) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.rawWeights hh S (VisibleRoute.raw A) q) (risk m q d))) :
    RawSecure hh S A q ↔
      Residual.Close (totalRaw m q h hh S A) (totalRaw m q h hh S (VisibleRoute.raw A)) := by
  have clean := (raw_total_iff pm pq room ph small).mp
    (raw_secure pm pq room ok pr ph small sec out ready d₀ few)
  rw [raw_total_iff pm pq room ph small]
  exact ⟨fun yes ↦ together yes clean,fun near ↦ near.transfer clean⟩

theorem raw_stable (ready : RawFast q A) (ok' : VisibleRoute.RawStable q A) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.rawWeights hh S (VisibleRoute.raw A) q) (risk m q d))) :
    RawSecure hh S A q := by
  rw [raw_total_iff pm pq room ph small,← VisibleRoute.raw_total hh S ok']
  exact (raw_total_iff pm pq room ph small).mp (raw_secure pm pq room ok pr ph small sec out ready d₀ few)

theorem raw_nine (ready : RawFast q A) (ok' : VisibleRoute.RawStable q A)
    (few : ∀ z, q z ≤ 8) : RawSecure hh S A q :=
  raw_stable pm pq room ok pr ph small sec out ready ok' le_rfl (nine_mass _ few)

end

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
