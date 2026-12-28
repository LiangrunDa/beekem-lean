module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityExtract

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

open Pinned (selectFlex selectRaw)

variable {j : Addresses m q} {t : Transcript (User (m z))}

theorem wrapped (F : EndFilter.Test (User (m z))) (mark : Supports p d j z t) :
    Supports p d j z (EndFilter.accept F t) := by
  intro yes
  have eq := (EndFilter.kept F t yes.2).1
  rw [eq] at yes ⊢
  exact mark yes

variable {S : Setup P bits} {hh : ∀ z, 0 < h z} (pq : PolyBound q) (u : Spot.Test m q)

theorem flex_wrapped {c : TaggedRun P bits m q} (mark : FlexSupports hh S c j) :
    FlexSupports hh S (c.restrict pq u) j := by
  intro z bit ω
  simp only [TaggedRun.restrict,selectFlex,FinalTests.flex_player,EndFilter.run_filter]
  exact wrapped _ (mark z bit ω)

theorem raw_wrapped {c : PlainRun P bits m q} (mark : RawSupports hh S c j) :
    RawSupports hh S (c.restrict pq u) j := by
  intro z bit ω
  simp only [PlainRun.restrict,selectRaw,FinalTests.raw_player,EndFilter.run_filter]
  exact wrapped _ (mark z bit ω)

end Primary

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
