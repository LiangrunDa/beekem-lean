module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawEndpoint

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
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

namespace Forcing

open Limit (Demands)
open Replay (RealLog)
open Attention (Law)

variable {p v : Demands m q} {t : Transcript (User (m z))}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (C : ByTables p) (s : Schedule q)

include pm in
theorem flex_cut (T : FlexCase P bits m q) (b : Nat) :
    ∃ X : FlexCase P bits m q, X.d = T.d ∧ FlexHard hh S s b X ∧ FlexGuess hh S s X (p X.d b) ∧
      ∀ z, flexKI S hh X.player z (s.win z) =
        magnitude (flexEvent hh S T (residual C (flexLaw hh S T) T.d pq b)) z (s.win z) := by
  let W := flexLaw hh S T
  obtain ⟨u,ok⟩ := enforce pm pq (implemented C W T.d pm pq b)
  let X := selectFlex pq s u T
  obtain ⟨away,yes⟩ := flex_forced C W pq s b X (flex_guess (hh := hh) (S := S) pq s T ok)
  exact ⟨X,rfl,⟨away,flex_spread pq s T ok (fun z ↦ thin C W T.d pq b (s.cap z))⟩,
    yes,flex_rate pq s T ok⟩

include pm pq room in
theorem flex_close (one : Immediate.FlexCheck S m (expanded m q)) (T : FlexCase P bits m q)
    (b : Nat) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (residual C (flexLaw hh S T) T.d pq b) z (clipped q z k)) := by
  obtain ⟨B,same⟩ := implemented C (flexLaw hh S T) T.d pm pq b
  rw [←same.flex T]
  exact B.flex_close pm pq room one T

include pm in
theorem raw_cut (A : RawCase P bits m q) (b : Nat) :
    ∃ X : RawCase P bits m q, X.d = A.d ∧ RawHard hh S s b X ∧ RawGuess hh S s X (p X.d b) ∧
      ∀ z, rawKI S hh X.player q z (s.win z) =
        magnitude (rawEvent hh S A (residual C (rawLaw hh S A) A.d pq b)) z (s.win z) := by
  let W := rawLaw hh S A
  obtain ⟨u,ok⟩ := enforce pm pq (implemented C W A.d pm pq b)
  let X := selectRaw pq s u A
  obtain ⟨away,yes⟩ := raw_forced C W pq s b X (raw_guess (hh := hh) (S := S) pq s A ok)
  exact ⟨X,rfl,⟨away,raw_spread pq s A ok (fun z ↦ thin C W A.d pq b (s.cap z))⟩,
    yes,raw_rate pq s A ok⟩

include pm pq room in
theorem raw_close (one : Immediate.RawCheck S m (expanded m q)) (A : RawCase P bits m q)
    (b : Nat) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (residual C (rawLaw hh S A) A.d pq b) z (clipped q z k)) := by
  obtain ⟨B,same⟩ := implemented C (rawLaw hh S A) A.d pm pq b
  rw [←same.raw A]
  exact B.raw_close pm pq room one A

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
