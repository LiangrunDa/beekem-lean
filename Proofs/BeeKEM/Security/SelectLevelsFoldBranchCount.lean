module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchTail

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

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

namespace Coverage

open ByRequest (uncovered uncovered_iff)
open Survives.Position (slice)
open Phase (windowEntry_hit)

open ByRequest.Share (join combine)
open Folded
open Adaptive.Ordinal (Chart)

variable {B C : Policies.Rules m q}

open LeafChoice (exposed)

def runsBound {M Q H : Nat} (posH : 0 < H) (k : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  min (RunBook.counters t).card
    ((exposed t).card + min (RunBook.billed posH k i t).card
      ((RunBook.history (exposed t) i t).card / (k+1)))

def countBound {M Q H : Nat} (posH : 0 < H) (k : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  min (Cuts.edits posH k i t) (runsBound posH k i t)

section
variable {M Q H : Nat} {posH : 0 < H} {i : Slot Q} {t : Transcript (User M)}

theorem runs_bound (run : Replay.RealLog Q posH k t) (hit : Screen.Accept k i.val t)
    (pos : 1 ≤ k) (full : Cuts.Full posH k i t) :
    RunBook.price posH k i t ≤ runsBound posH k i t := by
  apply le_min (RunBook.price_counters full run)
  have old := RunBook.price_billed run hit
  rw [RunBook.affected_eq run pos] at old
  have recent := RunBook.price_history run hit full pos
  omega

theorem count_local (run : Replay.RealLog Q posH k t) (hit : Screen.Accept k i.val t) :
    countBound posH k i t ≤ Accounting.localBound k i t :=
  (min_le_left ..).trans (Accounting.edits_local run hit)

theorem count_counters : countBound posH k i t ≤ (RunBook.counters t).card :=
  (min_le_right ..).trans (min_le_left ..)

theorem count_reports : countBound posH k i t ≤ (Exposure.reports t).card :=
  count_counters.trans Finset.card_image_le

end

def counted (m q : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  countBound (Varying.positive q z) k i t ≤ d

def CountTail (W : Law m) (q : Nat → Nat) :=
  ∀ R, Growing R → UniformSmall (error W (outside (atLevel (counted m q) R)))

theorem count_sub (pq : PolyBound q) (d : Nat) :
    ∃ e, Sub (outside (counted m q d)) (outside (mixed m q e)) := by
  obtain ⟨a,N,late⟩ := Past.fits_const pq d
  refine ⟨max a d,max N 1,fun z k hz pos cap i t run hit yes ↦ ?_⟩
  by_cases no : conflict m q z k t
  · exact .inl no
  have full := fits_here run hit no
  obtain ⟨after,positive⟩ := max_le_iff.mp hz
  apply Or.inr
  rcases min_le_iff.mp (yes.resolve_left no : countBound _ k i t ≤ d) with low|low
  · have le := Accounting.edits_peak
      ((Cuts.total_le run hit full).trans (Density.touched_bound run hit)) low
    exact .inl ((le.trans (late z after)).trans (Nat.pow_le_pow_right positive (le_max_left ..)))
  exact .inr (((runs_bound run hit pos full).trans low).trans (le_max_right ..))

theorem CountTail.mixed (few : CountTail W q) (real : Actual W q) (pq : PolyBound q) :
    MixedTail W q :=
  mixed_of real (counted m q) (fun _ _ _ _ _ le _ _ yes ↦ Nat.le_trans yes le)
    (count_sub pq) few

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
