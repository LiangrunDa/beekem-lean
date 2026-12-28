module

public import Proofs.BeeKEM.Security.VisibleRouteTraffic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Oracle
open Oracle.RandomBits (clipped)
open Phase.Private.Window
open FrontierBound (risk)
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

private theorem safe {t : Transcript (User (m z))} (d₀ : 3 ≤ d)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (good : TracePlan.Visible t ∧ check (q z) d k t) : ¬ risk m q d z k t := by
  rintro ⟨_,i,hit,bad⟩
  exact (good.2 i hit).safe run hit good.1 d₀ bad

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

theorem flex_peak (low : ∀ w : Pinned.Schedule q, Negligible fun z ↦ flexKI S hh T z (w.win z)) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,le⟩ := Reads.peak q (flexKI S hh T)
  refine ⟨_,low w,fun z k pos ↦ le_trans ?_ (le z k pos)⟩
  rw [Phase.Private.flex_eq,magnitude,Disclosure.flex_capped hh S T z k]
  exact le_rfl

theorem raw_peak (low : ∀ w : Pinned.Schedule q, Negligible fun z ↦ rawKI S hh A q z (w.win z)) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,le⟩ := Reads.peak q (rawKI S hh A q)
  refine ⟨_,low w,fun z k pos ↦ le_trans ?_ (le z k pos)⟩
  rw [Phase.Private.raw_eq,magnitude,Disclosure.raw_capped (q := q) hh S A z k]
  exact le_rfl

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
include pm pq room ok pr

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_schedule (w : Pinned.Schedule q) (ready : FlexFast T) (d₀ : 3 ≤ d)
    (good : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x))
        (w.win z) bit ω
      TracePlan.Visible t ∧ check (q z) d (w.win z) t) :
    Negligible fun z ↦ flexKI S hh T z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,tiny,bound⟩ := FrontierBound.flex_refined (hh := hh) pm pq room ok pr sec ready d₀
  refine tiny.mono fun z ↦ ?_
  have step := bound z _ (w.pos z)
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simp only [Attention.mass,cut] at step
  rw [Phase.Private.flex_eq,magnitude]
  refine (Cutoff.plus step).trans ((add_le_add le_rfl
    (Many.flex_le hh S T (FrontierBound.cold m q) z (w.win z))).trans ?_)
  rw [Many.flex_zero T (p := FrontierBound.cold m q) (fun j bit ω ↦ no_cold (good z j bit ω).1),
    Many.flex_zero T (p := risk m q d) ?_,add_zero,add_zero]
  · intro j bit ω
    refine safe d₀ ?_ (good z j bit ω)
    exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer T j.val z (Derived.tags x))
      (fun x ↦ Actor.tagged_limit (fix T j.val) z (Derived.tags x)) (w.win z) bit ω

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_schedule (w : Pinned.Schedule q) (ready : RawFast q A) (d₀ : 3 ≤ d)
    (good : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        Data.unchanged (fun _ ↦ rawPlayer q A j.val z) (w.win z) bit ω
      TracePlan.Visible t ∧ check (q z) d (w.win z) t) :
    Negligible fun z ↦ rawKI S hh A q z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,tiny,bound⟩ := FrontierBound.raw_refined (hh := hh) pm pq room ok pr sec out ready d₀
  refine tiny.mono fun z ↦ ?_
  have step := bound z _ (w.pos z)
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simp only [Attention.mass,cut] at step
  rw [Phase.Private.raw_eq,magnitude]
  refine (Cutoff.plus step).trans ((add_le_add le_rfl
    (Many.raw_le hh S A q (FrontierBound.cold m q) z (w.win z))).trans ?_)
  rw [Many.raw_zero A q (p := FrontierBound.cold m q) (fun j bit ω ↦ no_cold (good z j bit ω).1),
    Many.raw_zero A q (p := risk m q d) ?_,add_zero,add_zero]
  · intro j bit ω
    refine safe d₀ ?_ (good z j bit ω)
    exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
      (fun _ ↦ rawPlayer q A j.val z)
      (fun _ ↦ Actor.originals_limit q (fix A j.val) z) (w.win z) bit ω

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
