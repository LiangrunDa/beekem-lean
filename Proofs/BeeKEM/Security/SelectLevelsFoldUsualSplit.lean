module

public import Proofs.BeeKEM.Security.SelectLevelsFoldUsualGrowth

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

theorem meet_error (W : Law m) (u v : Many.Test m q) (z k : Nat) :
    error W (meet u v) z k ≤ error W u z k + error W v z k := by
  let j := clipped q z k
  refine le_trans ?_ ((W z j).union_le (Many.someSlot (notAt u) z j) (Many.someSlot (notAt v) z j))
  apply (W z j).mono
  rintro t ⟨i,hit,no⟩
  by_cases yes : u z j i t
  · exact .inr ⟨i,hit,fun other ↦ no ⟨yes,other⟩⟩
  exact .inl ⟨i,hit,yes⟩

theorem meet_iff (W : Law m) (u v : Many.Test m q) :
    UniformSmall (error W (meet u v)) ↔
      UniformSmall (error W u) ∧ UniformSmall (error W v) := by
  constructor
  · intro small
    constructor
    · refine small.mono fun z k _ ↦ ?_
      apply (W z (clipped q z k)).mono
      rintro t ⟨i,hit,no⟩
      exact ⟨i,hit,fun yes ↦ no yes.1⟩
    refine small.mono fun z k _ ↦ ?_
    apply (W z (clipped q z k)).mono
    rintro t ⟨i,hit,no⟩
    exact ⟨i,hit,fun yes ↦ no yes.2⟩
  exact fun ⟨few,low⟩ ↦ (few.add low).mono (fun z k _ ↦ meet_error W u v z k)

def free (m q : Nat → Nat) : Many.Test m q :=
  fun z k i t ↦ Cuts.Full (Varying.positive q z) k i t

def below (m q R : Nat → Nat) : Many.Test m q :=
  fun z k i t ↦ Cuts.price (Varying.positive q z) k i t ≤ z^(R z)

def within (m q R : Nat → Nat) : Many.Test m q :=
  fun z _ i t ↦ Accounting.adds i t ≤ R z

theorem by_split (real : Actual W q) :
    Approx W q ↔ UniformSmall (error W (free m q)) ∧
      ∀ R, Growing R → UniformSmall (error W (below m q R)) := by
  rw [by_growth real]
  have id_grows : Growing (fun z ↦ z) := ⟨monotone_id,fun _ ↦ le_rfl,fun n ↦ ⟨n,fun _ h ↦ h⟩⟩
  refine ⟨fun good ↦ ⟨?_,fun R rise ↦ ?_⟩,fun ⟨ok,few⟩ R rise ↦ ?_⟩
  · exact ((meet_iff W (free m q) (below m q _)).mp (good _ id_grows)).1
  · exact ((meet_iff W (free m q) (below m q R)).mp (good R rise)).2
  exact (meet_iff W (free m q) (below m q R)).mpr ⟨ok,few R rise⟩

theorem by_adds (pq : PolyBound q) (safe : UniformSmall (error W (free m q)))
    (few : ∀ R, Growing R → UniformSmall (error W (within m q R))) :
    Approx W q := by
  let B : Nat → Many.Test m q := fun d ↦ meet (free m q) (within m q (fun _ ↦ d))
  have nested : Nested B :=
    fun _ _ _ _ _ le _ _ yes ↦ ⟨yes.1,yes.2.trans le⟩
  have all : ∀ R, Growing R → UniformSmall (error W (atLevel B R)) :=
    fun R rise ↦ (meet_iff W (free m q) (within m q R)).mpr ⟨safe,few R rise⟩
  intro a
  obtain ⟨d,small⟩ := (thresholds _ nested W).mpr all a
  have bound : Past.invitations (B d) d := ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.2⟩
  exact ⟨B d,⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.1⟩,bound.cost pq,small⟩

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
