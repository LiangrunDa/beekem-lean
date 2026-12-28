module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionKI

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

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first first_value first_steps)
open Survives (Property)
open Survives.Focus (atSlot)

variable {E : Condition m q} {u v : Many.Test m q}

def pair (D E : Condition m q) : Options m q := FiniteChoice.family ![D,E]

def together (pq : PolyBound q) (D E : Condition m q) : Condition m q :=
  (pair D E).condition pq

def sameSlot (u v : Many.Test m q) : Many.Test m q :=
  fun z k i t ↦ u z k i (atSlot i t) ∧ v z k i (atSlot i t)

theorem joint (pq : PolyBound q) (left : Includes D u) (right : Includes E v) :
    Includes (together pq D E) (sameSlot u v) := by
  intro z k pos cap t log bad
  obtain ⟨hit,i,no⟩ := (Options.excluded_iff pq (pair D E) z k t).mp bad
  have l := left.focus (i := i) pos cap log hit (no (0 : Fin 2))
  have r := right.focus (i := i) pos cap log hit (no (1 : Fin 2))
  exact ⟨i,l.1,l.2,r.2⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem FlexPass.together (left : FlexPass hh S D) (right : FlexPass hh S E) :
    FlexPass hh S (Transfer.together pq D E) := by
  apply FiniteChoice.flex_combine pq ![D,E]
  intro a
  fin_cases a
  · exact left
  exact right

theorem RawPass.together (left : RawPass hh S D) (right : RawPass hh S E) :
    RawPass hh S (Transfer.together pq D E) := by
  apply FiniteChoice.raw_combine pq ![D,E]
  intro a
  fin_cases a
  · exact left
  exact right

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
