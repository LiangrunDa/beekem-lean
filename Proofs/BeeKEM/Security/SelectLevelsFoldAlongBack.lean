module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAlongLate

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexAlong (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type}
    (T : Tagged P bits m q σ r) (_ : FlexFast T) (s : Schedule q),
    FlexLate hh S u s T → Negligible (fun z ↦ flexKI S hh T z (s.win z))

theorem FlexAlong.mono (all : FlexAlong hh S v) (less : Output.Sub u v) :
    FlexAlong hh S u :=
  fun {_} pr {_} T fast s good ↦ all pr T fast s (good.mono less)

def RawAlong (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type}
    (A : Phase.Private.Original P bits m σ r) (_ : RawFast q A) (s : Schedule q),
    RawLate hh S u s A → Negligible (fun z ↦ rawKI S hh A q z (s.win z))

theorem RawAlong.mono (all : RawAlong hh S v) (less : Output.Sub u v) :
    RawAlong hh S u :=
  fun {_} pr {_} A fast s good ↦ all pr A fast s (good.mono less)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_back (all : FlexAlong hh S (core u)) : FlexTarget hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C s yes
  have low := all (PolyBound.const 0) C.player C.fast s (flex_runs C yes).late
  simp only [Phase.Private.flex_eq,magnitude,yes.rate] at low
  exact low

theorem raw_back (all : RawAlong hh S (core u)) : RawTarget hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C s yes
  have low := all (PolyBound.const 0) C.player C.fast s (raw_runs C yes).late
  simp only [Phase.Private.raw_eq,magnitude,yes.rate] at low
  exact low

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
