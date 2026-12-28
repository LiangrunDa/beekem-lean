module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchMenu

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

def mixed (m q : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  Cuts.price (Varying.positive q z) k i t ≤ z^d ∨ intervals m q d z k i t

def MixedTail (W : Law m) (q : Nat → Nat) :=
  ∀ R, Growing R → UniformSmall (error W (outside (atLevel (mixed m q) R)))

theorem mixed_iff :
    MixedTail W q ↔ ∀ a : Nat, ∃ d, Accuracy a (error W (outside (mixed m q d))) := by
  have nested : Nested (fun d ↦ outside (mixed m q d)) := by
    intro z k d e pos le i t yes
    exact yes.imp_right (fun pass ↦ pass.imp
      (fun low ↦ low.trans (Nat.pow_le_pow_right pos le)) (fun low ↦ Nat.le_trans low le))
  exact (thresholds _ nested W).symm

variable (pm : PolyBound m) (pq : PolyBound q)

include pm pq in
theorem mixed_menu (d : Nat) :
    ∃ B : Policies.Rules m q, Serves B (mixed m q d) :=
  ⟨_,(static_menu pm pq (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩).either (interval_menu pm pq d)⟩

include pm pq in
theorem MixedTail.approx (low : MixedTail W q) : Approximation W q := by
  intro a
  obtain ⟨d,small⟩ := mixed_iff.mp low a
  obtain ⟨B,good⟩ := mixed_menu pm pq d
  exact ⟨B,_,good,small⟩

theorem static_tail (real : Actual W q) (low : Controlled W q) : MixedTail W q := by
  apply mixed_iff.mpr
  intro a
  obtain ⟨d,small⟩ := (controlled_price real).mp low a
  exact ⟨d,real.weaken ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦
    yes.imp_right fun h ↦ .inl h.2⟩ small⟩

theorem mixed_of (real : Actual W q) (H : Nat → Many.Test m q) (nested : Nested H)
    (cheap : ∀ d, ∃ e, Sub (outside (H d)) (outside (mixed m q e)))
    (few : ∀ R, Growing R → UniformSmall (error W (outside (atLevel H R)))) :
    MixedTail W q := by
  have mono : Nested (fun d ↦ outside (H d)) :=
    fun _ _ _ _ pos le _ _ yes ↦ yes.imp_right (fun low ↦ nested pos le low)
  apply mixed_iff.mpr
  intro a
  obtain ⟨d,small⟩ := (thresholds _ mono W).mpr few a
  obtain ⟨e,sub⟩ := cheap d
  exact ⟨e,real.weaken sub small⟩

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
