module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsScreen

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (D : Library m q) (s : Schedule q)

theorem flex_rate (C : FlexCase P bits m q) (z : Nat) :
    magnitude (flexEvent hh S (flex_case pm pq D s C) (vote m)) z (s.win z) =
      magnitude (flexEvent hh S C (missed D C.d)) z (s.win z) :=
  (Cutoff.flex_vote (flex_scored (flex_guess pm pq D s C)) z).symm.trans
    (Cutoff.flex_rate pq s C (enforces pm pq D C.d) z)

def FlexCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (D : Library m q) :=
  ∀ (C : FlexCase P bits m q) (s : Schedule q),
    Cutoff.FlexGuess hh S s C (missed D C.d) →
    Negligible fun z ↦ magnitude (flexEvent hh S C (vote m)) z (s.win z)

theorem flex_necessary (all : Target.FlexTest hh S m q) : FlexCheck hh S D := by
  intro C w yes
  have le := (all C.d C.player C.fast C.before).schedule w.win w.pos
  exact le.mono fun z ↦ (Cutoff.flex_vote (flex_scored yes) z).ge

theorem raw_rate (C : RawCase P bits m q) (z : Nat) :
    magnitude (rawEvent hh S (raw_case pm pq D s C) (vote m)) z (s.win z) =
      magnitude (rawEvent hh S C (missed D C.d)) z (s.win z) :=
  (Cutoff.raw_vote (raw_scored (raw_guess pm pq D s C)) z).symm.trans
    (Cutoff.raw_rate pq s C (enforces pm pq D C.d) z)

def RawCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (D : Library m q) :=
  ∀ (C : RawCase P bits m q) (s : Schedule q),
    Cutoff.RawGuess hh S s C (missed D C.d) →
    Negligible fun z ↦ magnitude (rawEvent hh S C (vote m)) z (s.win z)

theorem raw_necessary (all : Target.RawTest hh S m q) : RawCheck hh S D := by
  intro C w yes
  have le := (all C.d C.player C.fast C.before).schedule w.win w.pos
  exact le.mono fun z ↦ (Cutoff.raw_vote (raw_scored yes) z).ge

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
