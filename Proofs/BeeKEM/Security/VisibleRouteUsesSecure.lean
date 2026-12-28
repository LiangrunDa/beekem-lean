module

public import Proofs.BeeKEM.Security.VisibleRouteUses
public import Proofs.BeeKEM.Security.VisibleRouteSpend

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Oracle
open Oracle.RandomBits (clipped)
open Phase.Private.Window
open Levels.Online
open Agreement
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

open Pinned (Schedule)
open ByRequest.Static
open scoped ENNReal

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
open VisibleRoute.Narrow
variable {L b : Nat → Nat} (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr ph small

variable (u : Policy m)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_uses (ready : FlexFast T) (uses : FlexUses T S.fill u)
    (pL : PolyBound L) (pos : ∀ z, 1 ≤ b z)
    (cap : ∀ z e x, ((u.plan z) e x).value ≤ b z)
    (good : ∀ z k, 1 ≤ k → k ≤ q z + 2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x))
          k bit ω
        ∀ i : Slot (q z), Screen.Accept k i.val t →
          let s := masked (u.plan z) t
          Cuts.Full (Varying.positive q z) (min (b z) k) i s ∧
            Cuts.price (Varying.positive q z) (min (b z) k) i s ≤ L z) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Transfer.Supported.flex_finish pm pq room ph small
  apply flex_peak
  intro w
  let v : Schedule q := ⟨fun z ↦ min (b z) (w.win z),fun z ↦ le_min (pos z) (w.pos z),
    fun z ↦ (min_le_right _ _).trans (w.cap z)⟩
  apply Negligible.mono (flex_spend (hh := hh) pm pq room ok pr w v u sec ready pL
    (fun _ ↦ min_le_right _ _)
    (fun z e x ↦ min_le_min_right _ (cap z e x)) ?_)
  · intro z
    simp only [Phase.Private.flex_eq,magnitude,totalFlex,Phase.Randomize.avg,Residual.flexTotal,
      PublicKeys.flexValue,uses.same,le_refl]
  intro z j bit ω
  simp only [uses.same]
  exact good z _ (w.pos z) (w.cap z) j bit ω

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_uses (ready : RawFast q A) (uses : RawUses q A S.fill u)
    (pL : PolyBound L) (pos : ∀ z, 1 ≤ b z)
    (cap : ∀ z e x, ((u.plan z) e x).value ≤ b z)
    (good : ∀ z k, 1 ≤ k → k ≤ q z + 2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          Data.unchanged (fun _ ↦ rawPlayer q A j.val z)
          k bit ω
        ∀ i : Slot (q z), Screen.Accept k i.val t →
          let s := masked (u.plan z) t
          Cuts.Full (Varying.positive q z) (min (b z) k) i s ∧
            Cuts.price (Varying.positive q z) (min (b z) k) i s ≤ L z) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Transfer.Supported.raw_finish pm pq room ph small
  apply raw_peak
  intro w
  let v : Schedule q := ⟨fun z ↦ min (b z) (w.win z),fun z ↦ le_min (pos z) (w.pos z),
    fun z ↦ (min_le_right _ _).trans (w.cap z)⟩
  apply Negligible.mono (raw_spend (hh := hh) pm pq room ok pr w v u sec out ready pL
    (fun _ ↦ min_le_right _ _)
    (fun z e x ↦ min_le_min_right _ (cap z e x)) ?_)
  · intro z
    simp only [Phase.Private.raw_eq,magnitude,totalRaw,Phase.Randomize.avg,Residual.rawTotal,
      PublicKeys.rawValue,uses.same,le_refl]
  intro z j bit ω
  simp only [uses.same]
  exact good z _ (w.pos z) (w.cap z) j bit ω

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
