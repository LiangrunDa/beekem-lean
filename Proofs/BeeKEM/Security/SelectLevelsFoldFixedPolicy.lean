module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOutputResult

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

namespace FixedPolicy

open Reach (Solo Entry Pool budget budget_poly)
open Attention (Law)
open Folded

def Fixed (Y : Solo m q) := ∀ z k, Y.atWindow z k = Y.atWindow z 1

def atSchedule (Y : Solo m q) (w : Schedule q) : Solo m q where
  atWindow z _ := Y.atWindow z (w.win z)
  fee := by
    obtain ⟨p,pp,fee⟩ := Y.fee
    exact ⟨p,pp,fun z _ _ ↦ fee z _ (w.pos z)⟩

abbrev FlexRun (P : Nat → Suite) (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :=
  {J : Share.FlexRun P bits pm pq // Fixed J.Y}

abbrev RawRun (P : Nat → Suite) (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :=
  {J : Share.RawRun P bits pm pq // Fixed J.Y}

variable (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)

def flex (J : FlexRun P bits pm pq) := Share.flex pm pq S J.val

def raw (J : RawRun P bits pm pq) := Share.raw pm pq S J.val

def root (J : RawRun P bits pm pq) := Share.root pm pq S J.val

def fromFlex (J : Static.FlexRun P bits pm pq) : FlexRun P bits pm pq :=
  ⟨⟨Static.solo pq J.F,J.X,J.win,J.hit⟩,fun _ _ ↦ rfl⟩

def fromRaw (J : Static.RawRun P bits pm pq) : RawRun P bits pm pq :=
  ⟨⟨Static.solo pq J.F,J.X,J.win,J.hit⟩,fun _ _ ↦ rfl⟩

theorem holds (Y : Solo m q) (w : Schedule q) (z : Nat) (t : Transcript (User (m z))) :
    ((condition pq (rules pm pq (atSchedule Y w).menu)).rule z (w.win z)).holds t ↔
    ((condition pq (rules pm pq Y.menu)).rule z (w.win z)).holds t := Iff.rfl

end FixedPolicy

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
