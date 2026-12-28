module

public import Proofs.BeeKEM.Security.SelectLevelsFoldScreenEndpoint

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin stage)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (s : Schedule q)

theorem flex_spread (T : FlexCase P bits m q) (ok : Enforces T.d e u)
    (low : ∀ z, Thin (flexLaw hh S T) T.d b z (s.win z) (e z (s.win z))) :
    Spread s T.d b (flexLaw hh S (selectFlex pq s u T)) := by
  intro z B
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  rw [Pinned.flex_weight pq s hh S T u z _ (fun _ h ↦ h.1)]
  refine le_trans ?_ (low z B)
  refine mul_le_mul_right ?_ _
  exact Replay.Script.weight (high := Varying.positive q z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T.player 0 z) (S.S z) (Actor.tagged_limit (fix T.player 0) z)
    (Family.space q z) (hh z) (fun t run yes ↦
      ⟨(ok.guesses z _ t run.log.toActual).mp ⟨yes.1.1,yes.2⟩,yes.1.2⟩)

theorem raw_spread (A : RawCase P bits m q) (ok : Enforces A.d e u)
    (low : ∀ z, Thin (rawLaw hh S A) A.d b z (s.win z) (e z (s.win z))) :
    Spread s A.d b (rawLaw hh S (selectRaw pq s u A)) := by
  intro z B
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  rw [Pinned.raw_weight pq s hh S A u z _ (fun _ h ↦ h.1)]
  refine le_trans ?_ (low z B)
  refine mul_le_mul_right ?_ _
  exact Replay.Script.weight (high := Varying.positive q z) (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (Family.space q z) (hh z) (fun t run yes ↦
      ⟨(ok.guesses z _ t run.log.toActual).mp ⟨yes.1.1,yes.2⟩,yes.1.2⟩)

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
