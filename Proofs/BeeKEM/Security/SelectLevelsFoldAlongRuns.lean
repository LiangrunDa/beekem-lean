module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAlongOne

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem flex_runs (C : FlexCase P bits m q)
    (yes : Many.Isolated.FlexYes hh S s u C.player) : FlexRuns hh S (core u) s C.player := by
  intro z j x
  refine one_run (u := u) (C.before.once z j (Derived.tags x)) ?_
  intro b ξ
  let i : Fin (Phase.Private.count (fun _ ↦ 0) z) :=
    ⟨j % _,Nat.mod_lt _ (Phase.Private.positive _ _)⟩
  have e : flexPlayer C.player i.val z = flexPlayer C.player j z := by
    unfold flexPlayer Actor.tagged
    rw [fix_eq]
    rfl
  have h := yes z i b (x,ξ)
  simp only [Endpoint.run,e] at h
  exact h

theorem raw_runs (C : RawCase P bits m q)
    (yes : Many.Isolated.RawYes hh S s u C.player) : RawRuns hh S (core u) s C.player := by
  intro z j x
  refine one_run (u := u) (C.before.once z j) ?_
  intro b ξ
  let i : Fin (Phase.Private.count (fun _ ↦ 0) z) :=
    ⟨j % _,Nat.mod_lt _ (Phase.Private.positive _ _)⟩
  have e : rawPlayer q C.player i.val z = rawPlayer q C.player j z := by
    unfold rawPlayer Actor.originals
    rw [fix_eq]
    rfl
  have h := yes z i b (x,ξ)
  simp only [Endpoint.run,e] at h
  exact h

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
