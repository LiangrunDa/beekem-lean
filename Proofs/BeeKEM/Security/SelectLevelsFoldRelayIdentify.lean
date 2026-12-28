module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelayRate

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

def identifies (u v : Many.Test m q) :=
  ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 → ∀ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄,
    Replay.RealLog (q z) (Varying.positive q z) k t → Screen.Accept k i.val t →
    u z k i t → (CountTests.denied m q z k i t ↔ v z k i t)

def Describes (W : Law m) (v : Many.Test m q) :=
  ∀ a : Nat, ∃ u, Past.affordable u ∧ identifies u v ∧ Accuracy a (error W u)

theorem identifies.cost (same : identifies u v) :
    RealSub q (mismatch (conflict m q) (Many.someSlot v)) (Many.someSlot (notAt u)) := by
  rintro z k pos cap t run (⟨⟨i,hit,has⟩,no⟩|⟨⟨i,hit,has⟩,no⟩)
  · exact ⟨i,hit,fun good ↦ no ⟨i,hit,(same pos cap run hit good).mp has⟩⟩
  exact ⟨i,hit,fun good ↦ no ⟨i,hit,(same pos cap run hit good).mpr has⟩⟩

theorem Describes.agrees (all : Describes W v) (real : Actual W q) :
    Acceptable W q (Many.someSlot v) := by
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨_,_,same,few⟩ := all a
  exact few.mono fun z k pos ↦ real same.cost (clipped_pos q z pos) (clipped_le q z k)

theorem Describes.controlled (all : Describes W v) (real : Actual W q) :
    Controlled W q := by
  intro a
  obtain ⟨u,low,_,few⟩ := all a
  exact ⟨u,low,real.weaken ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ .inr yes⟩ few⟩

theorem describes (low : Past.affordable u) (same : identifies u v)
    (few : UniformSmall (error W u)) : Describes W v :=
  fun a ↦ ⟨_,low,same,few.accuracy a⟩

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
