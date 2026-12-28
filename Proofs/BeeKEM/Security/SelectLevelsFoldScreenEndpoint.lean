module

public import Proofs.BeeKEM.Security.SelectLevelsFoldScreenTest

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

theorem endpoint {U : Suite} {n l : Nat}
    (ok : Enforces d e u) (s : Schedule q)
    (D : Data (User (m z)) (Draw U (m z) (q z) l) U n)
    (f : Transform (Draw U (m z) (q z) l) n)
    (B : Draw U (m z) (q z) l → Player U n (m z))
    (bit : Bool) (ω : Coins (Draw U (m z) (q z) l) (Bits n)) :
    let t := Endpoint.run D f (fun x ↦ EndFilter.wrap (u.run z (s.win z)) (B x)) (s.win z) bit ω
    t.guess = true → e z (s.win z) t := by
  rw [EndFilter.run_filter]
  exact ok.kept s _ (Timing.actual_derived D _ ω (fun _ ↦ bit) (B ω.1) f) rfl

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

def FlexGuess (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (T : FlexCase P bits m q) (e : PublicEvent m) :=
  ∀ z bit ω,
    let t := Endpoint.run
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer T.player 0 z (Derived.tags x)) (s.win z) bit ω
    t.guess = true → e z (s.win z) t

theorem flex_guess (pq : PolyBound q) (s : Schedule q) (T : FlexCase P bits m q)
    (ok : Enforces T.d e u) : FlexGuess hh S s (selectFlex pq s u T) e := by
  intro z bit ω
  simp only [selectFlex,FinalTests.flex_player]
  exact endpoint ok s
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer T.player 0 z (Derived.tags x)) bit ω

def RawGuess (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (A : RawCase P bits m q) (e : PublicEvent m) :=
  ∀ z bit ω,
    let t := Endpoint.run
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
      (fun _ ↦ rawPlayer q A.player 0 z) (s.win z) bit ω
    t.guess = true → e z (s.win z) t

theorem raw_guess (pq : PolyBound q) (s : Schedule q) (A : RawCase P bits m q)
    (ok : Enforces A.d e u) : RawGuess hh S s (selectRaw pq s u A) e := by
  intro z bit ω
  simp only [selectRaw,FinalTests.raw_player]
  exact endpoint ok s
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z) bit ω

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pq : PolyBound q) (s : Schedule q)

theorem flex_rate (T : FlexCase P bits m q) (ok : Enforces T.d e u) (z : Nat) :
    flexKI S hh (selectFlex pq s u T).player z (s.win z) =
      magnitude (flexEvent hh S T e) z (s.win z) := by
  rw [Pinned.flex_rate,ok.eq.flex T]

theorem raw_rate (A : RawCase P bits m q) (ok : Enforces A.d e u) (z : Nat) :
    rawKI S hh (selectRaw pq s u A).player q z (s.win z) =
      magnitude (rawEvent hh S A e) z (s.win z) := by
  rw [Pinned.raw_rate,ok.eq.raw A]

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
