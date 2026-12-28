module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrackTarget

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} (pq : PolyBound q)

theorem flex_meet {C : FlexCase P bits m q}
    (hits : FlexFixed hh S u s C.player) (inc : Includes D v) :
    Many.Isolated.FlexYes hh S s (meet u v) (Pinned.selectFlex pq s (gate D pq) C).player := by
  intro z j bit ω
  have yes := flex_yes (hh := hh) (S := S) pq inc s C.player z j bit ω
  simp only [Pinned.selectFlex,FinalTests.flex_player,EndFilter.run_filter] at yes ⊢
  intro hit
  obtain ⟨i,ok,cond⟩ := yes hit
  refine ⟨i,ok,?_,cond⟩
  obtain ⟨eq,_⟩ := EndFilter.kept _ _ hit
  rw [eq] at ok ⊢
  exact hits z j.val ω.1 bit ω.2 i ok

theorem raw_meet {C : RawCase P bits m q}
    (hits : RawFixed hh S u s C.player) (inc : Includes D v) :
    Many.Isolated.RawYes hh S s (meet u v) (Pinned.selectRaw pq s (gate D pq) C).player := by
  intro z j bit ω
  have yes := raw_yes (hh := hh) (S := S) pq inc s C.player z j bit ω
  simp only [Pinned.selectRaw,FinalTests.raw_player,EndFilter.run_filter] at yes ⊢
  intro hit
  obtain ⟨i,ok,cond⟩ := yes hit
  refine ⟨i,ok,?_,cond⟩
  obtain ⟨eq,_⟩ := EndFilter.kept _ _ hit
  rw [eq] at ok ⊢
  exact hits z j.val ω.1 bit ω.2 i ok

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
