module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsHigh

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

open OperationTrace (Locked Heavy errors flip middle)
open Cutoff (FlexGuess RawGuess Enforces scored)
open FinalTests (both negate)

variable {t : Transcript (User (m z))} {D : Library m q}

abbrev Region (m q : Nat → Nat) := Target.Selectors m q → PublicEvent m

def Sub (e g : Region m q) :=
  ∀ d z k t, Timing.Actual t.dag t.log → e d z k t → g d z k t

theorem sub_scored : Sub (m := m) (q := q) forced scored := fun _ _ _ _ _ yes ↦ yes.1

theorem large_scored : Sub (fun d ↦ large D d L) scored := fun _ _ _ _ _ yes ↦ yes.1

theorem sub_large (pq : PolyBound q) (pL : PolyBound L) :
    Sub (fun d ↦ spare (combine D d pq pL) d) (fun d ↦ large D d L) :=
  fun _ _ _ _ log yes ↦ expensive log yes

variable {e g : Region m q}

section
variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

theorem flex_map {C : FlexCase P bits m q} (sub : Sub e g) (yes : FlexGuess hh S s C (e C.d)) :
    FlexGuess hh S s C (g C.d) := by
  intro z b ω t on
  let A := flexPlayer C.player 0 z (Derived.tags ω.1)
  exact sub C.d z _ _ (Timing.actual_derived
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (s.win z) ω (fun _ ↦ b) A
    (Derived.transform (S.enc z) (S.decode z))) (yes z b ω on)

theorem raw_map {C : RawCase P bits m q} (sub : Sub e g) (yes : RawGuess hh S s C (e C.d)) :
    RawGuess hh S s C (g C.d) := by
  intro z b ω t on
  let A := rawPlayer q C.player 0 z
  exact sub C.d z _ _ (Timing.actual_derived
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (s.win z) ω (fun _ ↦ b) A
    Data.unchanged) (yes z b ω on)

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexOn (hh : ∀ z, 0 < h z) (S : Setup P bits) (e : Region m q) :=
  ∀ (C : FlexCase P bits m q) (w : Schedule q), FlexGuess hh S w C (e C.d) →
    Negligible fun z ↦ magnitude (flexEvent hh S C (vote m)) z (w.win z)

theorem flex_on (all : Target.FlexTest hh S m q) (sub : Sub e scored) :
    FlexOn hh S e := by
  intro C w yes
  have le := (all C.d C.player C.fast C.before).schedule w.win w.pos
  exact le.mono fun z ↦ (Cutoff.flex_vote (flex_map sub yes) z).ge

def RawOn (hh : ∀ z, 0 < h z) (S : Setup P bits) (e : Region m q) :=
  ∀ (C : RawCase P bits m q) (w : Schedule q), RawGuess hh S w C (e C.d) →
    Negligible fun z ↦ magnitude (rawEvent hh S C (vote m)) z (w.win z)

theorem raw_on (all : Target.RawTest hh S m q) (sub : Sub e scored) :
    RawOn hh S e := by
  intro C w yes
  have le := (all C.d C.player C.fast C.before).schedule w.win w.pos
  exact le.mono fun z ↦ (Cutoff.raw_vote (raw_map sub yes) z).ge

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
