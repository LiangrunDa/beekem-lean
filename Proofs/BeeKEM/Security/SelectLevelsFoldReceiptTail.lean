module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReceiptLimit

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

namespace Receipts

open Accounting.Receipt (met delivered again)
open RunBook.Restriction (latest)

def adequate (m q R : Nat → Nat) : Many.Test m q := fun z k _ t ↦
  ∀ i : Slot (q z), latest (q z) k t i →
    met k i t ∧ q z < i.val+2 + (R z+1)*(k+2)

def returns (m q : Nat → Nat) : Many.Test m q := fun z k j t ↦
  ∃ i : Slot (q z), latest (q z) k t i ∧ again (Varying.positive q z) k j i t

def exception (m q R : Nat → Nat) : PublicEvent m := fun z k t ↦
  ∃ i : Slot (q z), latest (q z) k t i ∧
    (¬met k i t ∨ i.val+2 + (R z+1)*(k+2) ≤ q z)

theorem exception_eq (m q R : Nat → Nat) :
    exception m q R = Many.someSlot (notAt (adequate m q R)) := by
  funext z k t
  apply propext
  constructor
  · rintro ⟨i,last,no⟩
    exact ⟨i,last.1,fun good ↦ no.elim (fun bad ↦ bad (good i last).1)
      (fun le ↦ le.not_gt (good i last).2)⟩
  rintro ⟨_,_,no⟩
  unfold notAt adequate at no
  push Not at no
  obtain ⟨i,last,low⟩ := no
  exact ⟨i,last,or_iff_not_imp_left.mpr (fun yes ↦ low (of_not_not yes))⟩

theorem smaller (m q R : Nat → Nat) : Sub (adequate m q R) (editsAt m q R) := by
  refine ⟨0,fun _ _ _ _ _ _ _ run hit yes ↦ ?_⟩
  obtain ⟨i,last,le⟩ := RunBook.Restriction.get_latest hit
  exact Accounting.Receipt.edits run last.1 le hit (yes i last).1 (yes i last).2

theorem same (m q R : Nat → Nat) : identifies (adequate m q R) (returns m q) := by
  intro z k _ _ j t run hit good
  constructor
  · rintro ⟨_,denied⟩
    obtain ⟨i,last,le⟩ := RunBook.Restriction.get_latest hit
    exact ⟨i,last,(Accounting.Receipt.denied_iff run last.1 le hit (good i last).1).mp denied⟩
  rintro ⟨i,last,bad⟩
  exact ⟨Native.present_of_hit run hit,
    (Accounting.Receipt.denied_iff run last.1 (last.2 _ hit) hit (good i last).1).mpr bad⟩

def Tail (W : Law m) (q : Nat → Nat) :=
  ∀ R, Growing R → UniformSmall (mass q W (exception m q R))

theorem Tail.describe (pq : PolyBound q) (few : Tail W q) : Describes W (returns m q) := by
  let B := fun d : Nat ↦ adequate m q (fun _ ↦ d)
  have nested : Nested B := by
    intro z k d e _ le _ t good i last
    exact ⟨(good i last).1,(good i last).2.trans_le
      (Nat.add_le_add_left (Nat.mul_le_mul_right (k+2) (Nat.succ_le_succ le)) _)⟩
  have small : ∀ R, Growing R → UniformSmall (error W (atLevel B R)) := by
    intro R grow
    have mass := few R grow
    rw [exception_eq] at mass
    exact mass
  intro a
  obtain ⟨d,low⟩ := (thresholds _ nested W).mpr small a
  exact ⟨B d,edits_cost (smaller ..) (Past.fits_const pq d),same ..,low⟩

theorem zero (real : Actual W q)
    (few : UniformSmall (mass q W (exception m q (fun _ ↦ 0)))) :
    UniformSmall (error W (oneFee m q)) := by
  rw [exception_eq] at few
  exact UniformSmall.iff_accuracy.mpr (fun a ↦ real.weaken (smaller ..) (few.accuracy a))

end Receipts

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
