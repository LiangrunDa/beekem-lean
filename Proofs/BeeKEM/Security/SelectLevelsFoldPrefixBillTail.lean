module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixBillLatest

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

namespace Prefix

open RunBook

open Restriction (latest shortCount)

def lastTooMany (m q R : Nat → Nat) : PublicEvent m := fun z k t ↦
  ¬conflict m q z k t ∧ ∃ i : Slot (q z), latest (q z) k t i ∧ R z < shortCount k i t

def LastTail (W : Law m) (q : Nat → Nat) :=
  ∀ R, Growing R → UniformSmall (mass q W (lastTooMany m q R))

def joint (m q : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  Cuts.price (Varying.positive q z) k i t ≤ z^d ∨ low m q d z k i t

def JointTail (W : Law m) (q : Nat → Nat) :=
  ∀ R, Growing R → UniformSmall (error W (outside (atLevel (joint m q) R)))

theorem joint_iff :
    JointTail W q ↔ ∀ a : Nat, ∃ d, Accuracy a (error W (outside (joint m q d))) := by
  have mono : Nested (fun d ↦ outside (joint m q d)) := by
    intro z k d e pos le i t yes
    exact yes.imp_right (fun h ↦ h.imp
      (fun small ↦ small.trans (Nat.pow_le_pow_right pos le)) (fun small ↦ Nat.le_trans small le))
  exact (thresholds _ mono W).symm

theorem JointTail.approx (pm : PolyBound m) (pq : PolyBound q) (few : JointTail W q) :
    Approximation W q := by
  intro a
  obtain ⟨d,small⟩ := joint_iff.mp few a
  have good := (static_menu pm pq (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩).either
    (serves pm pq d)
  exact ⟨_,_,good,small⟩

theorem from_mixed (real : Actual W q) (old : MixedTail W q) : JointTail W q := by
  apply joint_iff.mpr
  intro a
  obtain ⟨d,small⟩ := mixed_iff.mp old a
  refine ⟨d,real.weaken ⟨0,?_⟩ small⟩
  intro z k _ _ _ i t run hit yes
  by_cases bad : conflict m q z k t
  · exact .inl bad
  exact .inr ((yes.resolve_left bad).imp_right fun h ↦
    (Restriction.price_le run hit _ (fits_here run hit bad)).trans h)

theorem last_iff (m q R : Nat → Nat) :
    lastTooMany m q R = Many.someSlot (notAt (outside
      (fun z k i t ↦ shortCount k i t ≤ R z : Many.Test m q))) := by
  funext z k t
  apply propext
  rw [lastTooMany,← Restriction.latest_count]
  constructor
  · rintro ⟨no,i,hit,more⟩
    exact ⟨i,hit,fun ok ↦ more.not_ge (ok.resolve_left no)⟩
  rintro ⟨i,hit,no⟩
  exact ⟨fun bad ↦ no (.inl bad),i,hit,lt_of_not_ge fun le ↦ no (.inr le)⟩

theorem LastTail.joint (few : LastTail W q) (real : Actual W q) : JointTail W q := by
  intro R grow
  apply (few R grow).mono
  intro z k pos
  rw [last_iff]
  apply real _ (clipped_pos q z pos) (clipped_le q z k)
  rintro z k _ _ t run ⟨i,hit,no⟩
  have free := fits_here run hit (fun bad ↦ no (.inl bad))
  exact ⟨i,hit,fun small ↦ no (small.imp_right (fun h ↦
    .inr ((Restriction.price_counters _ free run).trans h)))⟩

theorem from_reports (old : ReportsTail W q) : LastTail W q := by
  intro R grow
  apply (old R grow).mono
  intro z k _
  apply (W z (clipped q z k)).mono
  rintro t ⟨no,i,last,more⟩
  exact ⟨⟨i,last.1⟩,no,more.trans_le Restriction.short_le⟩

end Prefix

end Intervals

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
