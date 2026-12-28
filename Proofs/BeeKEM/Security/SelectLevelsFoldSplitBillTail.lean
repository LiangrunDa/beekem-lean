module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSplitBillMenu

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

namespace Intervals

open RunBook.Restriction (restrictPolicy restrictMask result through)

namespace Split

open RunBook

open Restriction (front rowBill retained latest)

def JointTail (W : Law m) (q : Nat → Nat) :=
  ∀ R, Growing R → UniformSmall (error W (outside (atLevel (joint m q) R)))

def high (m q R : Nat → Nat) : PublicEvent m := fun z k t ↦
  ¬conflict m q z k t ∧
    ((∃ i : Slot (q z), Screen.Accept k i.val t ∧
      z^(R z) < Cuts.firstCost (Varying.positive q z) k i t) ∨
    ∃ j : Slot (q z), latest (q z) k t j ∧ R z < retained k j t)

def SeparateTail (W : Law m) (q : Nat → Nat) :=
  ∀ R, Growing R → UniformSmall (mass q W (high m q R))

theorem joint_iff :
    JointTail W q ↔ ∀ a : Nat, ∃ d, Accuracy a (error W (outside (joint m q d))) := by
  have mono : Nested (fun d ↦ outside (joint m q d)) := by
    intro z k d e pos le i t yes
    have pow := Nat.pow_le_pow_right pos le
    refine yes.imp_right (fun h ↦ h.imp ?_ ?_)
    · exact fun first ↦ first.imp (fun small ↦ small.trans pow) (fun small ↦ Nat.le_trans small le)
    exact fun second ↦ ⟨second.1.trans pow,second.2.trans le⟩
  exact (thresholds _ mono W).symm

theorem JointTail.approx (pm : PolyBound m) (pq : PolyBound q) (few : JointTail W q) :
    Approximation W q := by
  intro a
  obtain ⟨d,small⟩ := joint_iff.mp few a
  obtain ⟨_,good⟩ := combine_serves pm pq d
  exact ⟨_,_,good,small⟩

theorem from_prefix (old : Prefix.JointTail W q) : JointTail W q := by
  intro R grow
  apply (old R grow).mono
  intro z k _
  apply (W z (clipped q z k)).mono
  rintro t ⟨i,hit,no⟩
  exact ⟨i,hit,fun yes ↦ no (yes.imp_right .inl)⟩

theorem SeparateTail.joint (few : SeparateTail W q) (real : Actual W q) : JointTail W q := by
  intro R grow
  apply (few R grow).mono
  intro z k pos
  apply real _ (clipped_pos q z pos) (clipped_le q z k)
  rintro z k _ _ t run ⟨i,hit,no⟩
  have clean : ¬ conflict m q z k t := fun bad ↦ no (.inl bad)
  refine ⟨clean,?_⟩
  by_cases left : Cuts.firstCost (Varying.positive q z) k i t ≤ z^(R z)
  · obtain ⟨j,last,le⟩ := Restriction.get_latest hit
    refine .inr ⟨j,last,lt_of_not_ge fun enough ↦ ?_⟩
    have full := fits_here run hit clean
    exact no (.inr (.inr ⟨left,(Restriction.rowBill_retained full run).trans
      ((Restriction.retained_mono le).trans enough)⟩))
  exact .inl ⟨i,hit,lt_of_not_ge left⟩

end Split

end Intervals

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
