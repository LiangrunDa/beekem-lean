module

public import Proofs.BeeKEM.PPT.Frontier.LitStable
public import Proofs.BeeKEM.PPT.Frontier.LitClear

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.HistoryClient

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Levels Agreement Levels.Family Levels.Family.Disclosure.Reads
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open FrontierBound (risk)
open Attention (mass)
open Oracle.RandomBits (clipped_pos clipped_le)

private theorem stable_endpoint {P : Suite} {Ω σ : Type} {m n q k : Nat}
    {fill : P.SK} {C : Ω → Actor (User m) (Response (User m) P n) σ}
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ok : ∀ x, VisibleRoute.Secret.Stable fill (C x) q)
    (pos : 1 ≤ k) (b : Bool) (ω : Coins Ω (Bits n)) :
    Endpoint.run D f
      (fun x ↦ VisibleRoute.run (Redact.overlay fill k ((C x).player q))) k b ω =
      VisibleRoute.project (Endpoint.run D f (fun x ↦ (C x).player q) k b ω) := by
  rw [VisibleRoute.Secret.endpoint, Endpoint.run, Endpoint.run,
    (ok ω.1).run D f pos ω (fun _ ↦ b) 0]

private theorem eventually_empty {m q : Nat → Nat} {W : Attention.Law m} {e : PublicEvent m}
    (no : ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 → (W z k).value (e z k) = 0) :
    UniformSmall (mass q W e) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp no
  refine UniformSmall.iff_accuracy.mpr fun _ ↦ ⟨N,fun z hz k pos ↦ ?_⟩
  rw [mass,hN z hz _ (clipped_pos q z pos) (clipped_le q z k),mul_zero]
  exact zero_le_one

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_traffic (S : Setup P bits) (T : Tagged P bits m q σ r)
    (ok : VisibleRoute.Secret.FlexStable S.fill T) {d : Nat} (low : 3 ≤ d)
    (good : ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (Varying.height q z) (Varying.positive q z)
          (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
          (fun x ↦ flexPlayer T j.val z (Derived.tags x)) k bit ω
        Wallet.check (q z) d k t) :
    UniformSmall (mass q (flexLaw S T) (risk m q d)) := by
  apply eventually_empty
  filter_upwards [good] with z hz
  intro k pos cap
  apply Many.flex_zero (flex S (zero r) T k)
  intro j bit ω
  refine Wallet.outside low ?_ ?_ (hz k pos cap j bit ω)
  · exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
      (generate (m z) (q z) (Varying.height q z) (Varying.positive q z) (S.K z) (S.e z))
      (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer (flex S (zero r) T k) j.val z (Derived.tags x))
      (fun x ↦ Actor.tagged_limit (fix (flex S (zero r) T k) j.val) z (Derived.tags x)) k bit ω
  simp only [flex_play,zero,VisibleRoute.Prefix.zero,ScreenLog.current pos cap]
  simp only [flexPlayer,Actor.tagged,Actor.select,fix_eq]
  exact stable_endpoint _ _ (fun x ↦ ok z j (Derived.tags x)) pos bit ω

theorem raw_traffic (S : Setup P bits) (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (ok : VisibleRoute.Secret.RawStable S.fill q D) {d : Nat} (low : 3 ≤ d)
    (good : ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (Varying.height q z) (Varying.positive q z)
          (S.K z) (S.e z)) Data.unchanged (fun _ ↦ rawPlayer q D j.val z) k bit ω
        Wallet.check (q z) d k t) :
    UniformSmall (mass q (rawLaw S D q) (risk m q d)) := by
  apply eventually_empty
  filter_upwards [good] with z hz
  intro k pos cap
  apply Many.raw_zero (raw S q (zero r) D k) q
  intro j bit ω
  refine Wallet.outside low ?_ ?_ (hz k pos cap j bit ω)
  · exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
      (generate (m z) (q z) (Varying.height q z) (Varying.positive q z) (S.K z) (S.e z))
      Data.unchanged (fun _ ↦ rawPlayer q (raw S q (zero r) D k) j.val z)
      (fun _ ↦ Actor.originals_limit q (fix (raw S q (zero r) D k) j.val) z) k bit ω
  simp only [raw_play,zero,VisibleRoute.Prefix.zero,ScreenLog.current pos cap]
  simp only [rawPlayer,Actor.originals,fix_eq]
  exact stable_endpoint _ _ (fun _ ↦ ok z j) pos bit ω

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.HistoryClient
