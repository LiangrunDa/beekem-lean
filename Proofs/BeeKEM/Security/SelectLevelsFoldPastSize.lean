module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPastFee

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

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Past

open Transfer (meet)
open Transfer.Output (Sub never)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable {u v : Many.Test m q} {R : Nat → Nat}

def fits (q R : Nat → Nat) := PolyBound (fun z ↦ Accounting.peak (q z - 1) (R z))

def bounded (u : Many.Test m q) (R : Nat → Nat) :=
  Sub u (fun z _ i t ↦ (t.dag.past (i.val+1)).card ≤ R z)

def affordable (u : Many.Test m q) := ∃ L : Nat → Nat, PolyBound L ∧
  Sub u (fun z k i t ↦ Cuts.Full (Varying.positive q z) k i t →
    Cuts.price (Varying.positive q z) k i t ≤ L z)

def denied (u : Many.Test m q) : Many.Test m q := fun z k i t ↦
  u z k i t ∧ ¬ Cuts.Full (Varying.positive q z) k i t

theorem fits_const (pq : PolyBound q) (d : Nat) : fits q (fun _ ↦ d) := by
  obtain ⟨a,N,late⟩ := pow_poly (pq.add (PolyBound.const 1)) d
  exact ⟨a,N,fun z hz ↦ (Accounting.peak_pow (q z) d).trans (late z hz)⟩

theorem bounded.cost (size : bounded u R) (few : fits q R) : affordable u := by
  obtain ⟨N,late⟩ := size
  exact ⟨_,few,N,fun _ _ hz pos cap _ _ run hit yes full ↦
    Accounting.fee_bound run hit full (late hz pos cap run hit yes)⟩

theorem left (u : Many.Test m q) : Sub (denied u) u :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.1⟩

theorem affordable.remaining (low : affordable u) :
    ∃ L : Nat → Nat, PolyBound L ∧
      Sub (meet u (CountTests.residual m q L)) (denied u) := by
  obtain ⟨L,pL,N,late⟩ := low
  refine ⟨L,pL,N,fun _ _ hz pos cap _ _ run hit yes ↦ ⟨yes.1,?_⟩⟩
  rcases yes.2 with no|high
  · exact no.2
  exact (high.2.2.2.not_ge (late hz pos cap run hit yes.1 high.2.1)).elim

def clear (u : Many.Test m q) :=
  Sub u (fun z k i t ↦ Cuts.Full (Varying.positive q z) k i t)

theorem clear.empty (good : clear u) : Sub (denied u) (never m q) := by
  obtain ⟨N,late⟩ := good
  exact ⟨N,fun _ _ hz pos cap _ _ run hit yes ↦ yes.2 (late hz pos cap run hit yes.1)⟩

end Past

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
