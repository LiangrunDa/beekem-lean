module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocalGroupTest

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

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

abbrev Value (M : Nat) := (Transcript (User M) → Prop) → ℝ

variable (f : Value M) (label : Transcript (User M) → Fin n)
    (F H : EndFilter.Test (User M)) (k : Nat)

def rest (F H : EndFilter.Test (User M)) (k : Nat) (t : Transcript (User M)) :=
  EndFilter.scored F k t ∧ ¬(H t).value = true

noncomputable def cell (p : Transcript (User M) → Prop) (j : Fin n) :=
  f (fun t ↦ p t ∧ label t = j)

noncomputable def amount (p : Transcript (User M) → Prop) :=
  ∑ j, |cell f label p j|

noncomputable def distance :=
  ∑ j, |cell f label (EndFilter.scored F k) j - cell f label (rest F H k) j|

theorem parts (add : Additive f) (j : Fin n) :
    cell f label (EndFilter.scored F k) j =
      cell f label (EndFilter.scored (joint F H) k) j + cell f label (rest F H k) j := by
  unfold cell
  rw [← add.2 _ _ (fun _ h a ↦ h.1.2 ((Bool.and_eq_true _ _).mp a.1.2).2)]
  congr 1
  funext t
  simp only [EndFilter.scored,joint,rest,Bool.and_eq_true]
  exact propext (by tauto)

theorem distance_eq (add : Additive f) :
    distance f label F H k = amount f label (EndFilter.scored (joint F H) k) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [parts f label F H k add j,add_sub_cancel_right]

theorem change :
    |amount f label (EndFilter.scored F k) - amount f label (rest F H k)| ≤ distance f label F H k := by
  unfold amount distance
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ ↦ abs_abs_sub_abs_le_abs_sub ..)

theorem by_sign (C : Classifier part) (i : Slot Q) (add : Additive f) :
    let sign := Spot.sign (cell f (part i) (EndFilter.scored (joint F H) k))
    distance f (part i) F H k =
      f (EndFilter.scored (select F H C i sign true) k) - f (EndFilter.scored (select F H C i sign false) k) := by
  intro sign
  have eq (b : Bool) : EndFilter.scored (select F H C i sign b) k =
      fun t ↦ EndFilter.scored (joint F H) k t ∧ sign (part i t) = b := by
    funext t
    simp only [EndFilter.scored,select_eq,and_assoc]
  rw [distance_eq f _ F H k add,eq,eq]
  exact add.variation (EndFilter.scored (joint F H) k) (part i)

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
