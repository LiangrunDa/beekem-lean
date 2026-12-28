module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityCode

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

namespace Primary

open Instant.Priority (Key First slots inspect)
open Pinned.Ancestry (audit)
open Cutoff (vote)
variable {z : Nat} {d : Target.Selectors m q} {p : Flags m}

abbrev Addresses (m q : Nat → Nat) := ∀ z, Key (m z) (q z)

def size (m q : Nat → Nat) (z : Nat) := (m z+1) + q z

theorem size_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (size m q) :=
  (pm.add (PolyBound.const 1)).add pq

def width (d : Target.Selectors m q) (z : Nat) := Instant.Priority.slots (m z) (d z).2.2.1

theorem width_le (d : Target.Selectors m q) (z : Nat) : width d z ≤ size m q z :=
  Nat.add_le_add_left (Nat.le_of_lt_succ (d z).2.2.1.isLt) _

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) :
    PolyBound (width d) := by
  obtain ⟨c,n,le⟩ := size_poly pm pq
  exact ⟨c,n,fun z hz ↦ (width_le d z).trans (le z hz)⟩

variable (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)

def groups : Grouping m q where
  size := width d
  poly := width_poly pm pq d
  part z _ _ t := Instant.Priority.code (d z).2.2.1
    (inspect (height q z) (d z).2.2.1 t).value
  code z _ := ⟨fun _ t ↦
    let a := inspect (height q z) (d z).2.2.1 t
    ⟨Instant.Priority.code (d z).2.2.1 a.value,a.steps+8⟩,fun _ _ ↦ rfl⟩
  time := ⟨_,(Instant.Priority.fee_poly pm pq (poly_height pq)).add (PolyBound.const 8),
    fun _ _ _ _ _ len views ↦
      Nat.add_le_add_right (Instant.Priority.inspect_steps _ _ len views) 8⟩

def decode (j : Pinned.Choice (groups pm pq d)) : Addresses m q :=
  fun z ↦ Instant.Priority.parse (d z).2.2.1 (j z)

def stamp (j : Pinned.Choice (groups pm pq d)) : Spot.Test m q :=
  Pinned.cell d (groups pm pq d) (audit pm pq d) j

end Primary

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
