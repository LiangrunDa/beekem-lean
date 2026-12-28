module

public import Proofs.BeeKEM.Security.SelectLevelsFoldScreenWeight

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

def far (d : Target.Selectors m q) (b : Nat) :=
  apart b (fun z ↦ z^b) (fun z ↦ z^b) d

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (s : Schedule q)

def FlexHard (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q) (b : Nat)
    (T : FlexCase P bits m q) :=
  FlexGuess hh S s T (far T.d b) ∧ Spread s T.d b (flexLaw hh S T)

include pm in
theorem flex_cut (T : FlexCase P bits m q) (b : Nat) :
    ∃ X : FlexCase P bits m q, X.d = T.d ∧ FlexHard hh S s b X ∧
      ∀ z, flexKI S hh X.player z (s.win z) =
        magnitude (flexEvent hh S T (Limit.stage (flexLaw hh S T) T.d pq b)) z (s.win z) := by
  let W := flexLaw hh S T
  obtain ⟨u,ok⟩ := enforce pm pq (Limit.implement W T.d pm pq b)
  refine ⟨selectFlex pq s u T,rfl,⟨?_,flex_spread pq s T ok
    (fun z ↦ Limit.stage_thin W T.d pq b (s.cap z))⟩,flex_rate pq s T ok⟩
  intro z bit ω t yes
  exact (flex_guess (hh := hh) (S := S) pq s T ok z bit ω yes).2

def RawHard (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q) (b : Nat)
    (A : RawCase P bits m q) :=
  RawGuess hh S s A (far A.d b) ∧ Spread s A.d b (rawLaw hh S A)

include pm in
theorem raw_cut (A : RawCase P bits m q) (b : Nat) :
    ∃ X : RawCase P bits m q, X.d = A.d ∧ RawHard hh S s b X ∧
      ∀ z, rawKI S hh X.player q z (s.win z) =
        magnitude (rawEvent hh S A (Limit.stage (rawLaw hh S A) A.d pq b)) z (s.win z) := by
  let W := rawLaw hh S A
  obtain ⟨u,ok⟩ := enforce pm pq (Limit.implement W A.d pm pq b)
  refine ⟨selectRaw pq s u A,rfl,⟨?_,raw_spread pq s A ok
    (fun z ↦ Limit.stage_thin W A.d pq b (s.cap z))⟩,raw_rate pq s A ok⟩
  intro z bit ω t yes
  exact (raw_guess (hh := hh) (S := S) pq s A ok z bit ω yes).2

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
