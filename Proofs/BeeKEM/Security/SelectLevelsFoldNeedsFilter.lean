module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsAdd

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {e g : Region m q} {u : Spot.Test m q}

theorem FlexOn.filter (pq : PolyBound q) (pass : FlexOn hh S g) (sub : Sub e g)
    (yes : Sub g scored) (C : FlexCase P bits m q) (w : Schedule q)
    (ok : Enforces C.d (e C.d) u) :
    Negligible (fun z ↦ magnitude (flexEvent hh S C (e C.d)) z (w.win z)) := by
  let B := Pinned.selectFlex pq w u C
  have kept : FlexGuess hh S w B (g B.d) :=
    flex_map (C := B) sub (Cutoff.flex_guess pq w C ok)
  refine (pass B w kept).mono (fun z ↦ ?_)
  exact ((Cutoff.flex_rate pq w C ok z).symm.trans
    (Cutoff.flex_vote (flex_map yes kept) z)).le

theorem RawOn.filter (pq : PolyBound q) (pass : RawOn hh S g) (sub : Sub e g)
    (yes : Sub g scored) (C : RawCase P bits m q) (w : Schedule q)
    (ok : Enforces C.d (e C.d) u) :
    Negligible (fun z ↦ magnitude (rawEvent hh S C (e C.d)) z (w.win z)) := by
  let B := Pinned.selectRaw pq w u C
  have kept : RawGuess hh S w B (g B.d) :=
    raw_map (C := B) sub (Cutoff.raw_guess pq w C ok)
  refine (pass B w kept).mono (fun z ↦ ?_)
  exact ((Cutoff.raw_rate pq w C ok z).symm.trans
    (Cutoff.raw_vote (raw_map yes kept) z)).le

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
