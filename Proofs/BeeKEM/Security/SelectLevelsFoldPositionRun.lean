module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionLocal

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (norm)

namespace OnePolicy

structure FlexRun (P : Nat → Suite) (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (B : Policies.Rules m q) where
  index : Choice B
  X : FlexCase P bits m q
  win : Schedule q
  hit : Transfer.FlexFixed (condition pq (rules pm pq (pick B pq index).menu)) win X.player

structure RawRun (P : Nat → Suite) (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (B : Policies.Rules m q) where
  index : Choice B
  X : RawCase P bits m q
  win : Schedule q
  hit : Transfer.RawFixed (condition pq (rules pm pq (pick B pq index).menu)) win X.player

variable (pm : PolyBound m) (pq : PolyBound q) (B : Policies.Rules m q) (S : Setup P bits)

def flex (J : FlexRun P bits pm pq B) :=
  (pick B pq J.index).menu.flex (Spot.always m q) pm pq S J.X

def raw (J : RawRun P bits pm pq B) :=
  (pick B pq J.index).menu.raw (Spot.always m q) pm pq S J.X

def root (J : RawRun P bits pm pq B) :=
  (pick B pq J.index).menu.root (Spot.always m q) pm pq S J.X

end OnePolicy

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
