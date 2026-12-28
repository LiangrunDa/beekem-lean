module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLedgerTrack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

namespace Coverage

open ByRequest (uncovered uncovered_iff)
open Survives.Position (slice)
open Phase (windowEntry_hit)

theorem Approximation.tracks (good : Approximation W q) (real : Actual W q)
    (pm : PolyBound m) (pq : PolyBound q) {G : Condition m q → Prop}
    (pass : ∀ B : Policies.Rules m q, G (ByRequest.condition pq (ByRequest.rules pm pq B))) :
    Tracks W (conflict m q) G := by
  intro a
  obtain ⟨B,small⟩ := (approx_iff real).mp good a
  refine ⟨_,pass B,?_⟩
  rw [ByRequest.excluded]
  exact small

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.flex pm pq S))
include sec

theorem flex_close (ready : FlexFast T) (good : Approximation (Many.flexWeights hh S T) q) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (conflict m q) z (clipped q z k)) :=
  flex_tracks pm pq pr ok.bits ready (good.tracks (flex_actual T) pm pq
    (ByRequest.FixedPolicy.flex_pass pm pq room ok sec))

include ph small in
theorem flex_iff (ready : FlexFast T) (good : Approximation (Many.flexWeights hh S T) q) :
    FlexSecure hh S T ↔ WindowSmall q (Many.flexGap hh S T (conflict m q)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki : FlexSecure hh S T ↔ UniformSmall (magnitude (totalFlex hh S T)) := by
    rw [← Phase.Private.flex_eq]
    exact ⟨fun secure ↦ secure.1,flex_finish pm pq room ph small⟩
  exact ki.trans ((flex_close pm pq room ok pr sec ready good).iff_small.trans (window_iff ..))

include ph small in
theorem flex_secure (ready : FlexFast T) (good : Approximation (Many.flexWeights hh S T) q)
    (few : UniformSmall (mass q (Many.flexWeights hh S T) (conflict m q))) :
    FlexSecure hh S T := by
  apply (flex_iff pm pq room ok pr ph small sec ready good).mpr
  rw [← window_iff]
  exact few.mono (fun z k _ ↦ Many.flex_le hh S T (conflict m q) z (clipped q z k))

end

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J))
include sec out

theorem raw_close (ready : RawFast q A) (good : Approximation (Many.rawWeights hh S A q) q) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (conflict m q) z (clipped q z k)) :=
  raw_tracks pm pq pr ok.bits ready (good.tracks (raw_actual A) pm pq
    (ByRequest.FixedPolicy.raw_pass pm pq room ok sec out))

include ph small in
theorem raw_iff (ready : RawFast q A) (good : Approximation (Many.rawWeights hh S A q) q) :
    RawSecure hh S A q ↔ WindowSmall q (Many.rawGap hh S A q (conflict m q)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki : RawSecure hh S A q ↔ UniformSmall (magnitude (totalRaw m q h hh S A)) := by
    rw [← Phase.Private.raw_eq]
    exact ⟨fun secure ↦ secure.1,raw_finish pm pq room ph small⟩
  exact ki.trans ((raw_close pm pq room ok pr sec out ready good).iff_small.trans (window_iff ..))

include ph small in
theorem raw_secure (ready : RawFast q A) (good : Approximation (Many.rawWeights hh S A q) q)
    (few : UniformSmall (mass q (Many.rawWeights hh S A q) (conflict m q))) :
    RawSecure hh S A q := by
  apply (raw_iff pm pq room ok pr ph small sec out ready good).mpr
  rw [← window_iff]
  exact few.mono (fun z k _ ↦ Many.raw_le hh S A q (conflict m q) z (clipped q z k))

end

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
