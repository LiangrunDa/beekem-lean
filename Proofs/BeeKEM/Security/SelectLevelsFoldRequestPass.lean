module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRequestEach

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

variable (pq : PolyBound q)

theorem fixed_each {V : Suite} {n : Nat} {X : Player V n (m z)}
    {d : Target.Choice (m z) (q z)} (one : Target.Before d X)
    (good : Fixed ((each pq D).rule z k) k X) : Fixed (D.rule z k) k X := by
  intro Ω G f b ω
  dsimp only
  intro hit
  have yes := good G f b ω hit d.2.2.2
  rw [Survives.Position.recovered (one.run G f k ω (fun _ ↦ b)) hit.2] at yes
  exact (D.rule z k).moves (Survives.visible _) yes

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

theorem FlexPass.each (ok : FlexPass hh S D) : FlexPass hh S (Transfer.each pq D) := by
  intro C w hit
  apply ok C w
  intro z i ids
  exact fixed_each pq (C.before z i ids) (hit z i ids)

theorem RawPass.each (ok : RawPass hh S D) : RawPass hh S (Transfer.each pq D) := by
  intro C w hit
  apply ok C w
  intro z i
  exact fixed_each pq (C.before z i) (hit z i)

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
