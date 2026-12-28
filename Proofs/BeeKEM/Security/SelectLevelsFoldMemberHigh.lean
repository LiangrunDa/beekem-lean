module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMemberPrice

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

open Accounting (adds)
open Shape (High witness)

def invitations (u : Many.Test m q) (d : Nat) :=
  Sub u (fun _ _ i t ↦ adds i t ≤ d)

def expanding (u : Many.Test m q) :=
  ∀ d : Nat, Sub u (fun _ _ i t ↦ d < adds i t)

theorem invitations.cost {d : Nat} (few : invitations u d) (pq : PolyBound q) : affordable u := by
  obtain ⟨N,late⟩ := few
  exact ⟨_,fits_const pq (Accounting.capacity d),N,fun _ _ hz pos cap _ _ run hit yes full ↦
    Accounting.price_of_adds run hit full (late hz pos cap run hit yes)⟩

theorem high_expands {J : Shape.Curve m q} (pq : PolyBound q) (high : High J) :
    expanding (witness J) := by
  intro d
  obtain ⟨N,late⟩ := Small.eventual high (fits_const pq (Accounting.capacity d))
  exact ⟨N,fun _ _ hz _ _ _ _ run hit yes ↦ lt_of_not_ge fun few ↦
    (late hz yes).not_ge (Accounting.price_of_adds run hit yes.2.1 few)⟩

theorem expanding.threshold (big : expanding u) :
    ∃ R, Growing R ∧ Sub u (fun z _ i t ↦ R z < adds i t) := by
  classical
  unfold expanding Transfer.Output.Sub at big
  choose start late using big
  let r := fun z ↦ Nat.findGreatest (fun n ↦ start n ≤ z) z
  have mono : Monotone r := fun _ _ le ↦ Nat.findGreatest_mono (fun _ ok ↦ ok.trans le) le
  have rise (n : Nat) : ∃ l, ∀ z ≥ l, n ≤ r z := by
    refine ⟨max n (start n),fun z hz ↦ ?_⟩
    exact Nat.le_findGreatest (max_le_iff.mp hz).1 (max_le_iff.mp hz).2
  refine ⟨r,⟨mono,fun z ↦ Nat.findGreatest_le z,rise⟩,start 0,?_⟩
  intro z k hz pos cap i t run hit yes
  have ok : start (r z) ≤ z :=
    Nat.findGreatest_spec (P := fun n ↦ start n ≤ z) (Nat.zero_le _) hz
  exact late (r z) ok pos cap run hit yes

def growing (J : Shape.Curve m q) (R : Nat → Nat) : Many.Test m q :=
  fun z k i t ↦ Small.wide J z k i t ∧ R z < adds i t

theorem high_sub {J : Shape.Curve m q} (pq : PolyBound q) (high : High J) :
    ∃ R, Growing R ∧ Sub (witness J) (growing J R) := by
  obtain ⟨R,rise,N,large⟩ := (high_expands pq high).threshold
  obtain ⟨M,wide⟩ := Small.widen pq high
  refine ⟨R,rise,max N M,fun _ _ hz pos cap _ _ run hit yes ↦ ?_⟩
  obtain ⟨left,right⟩ := max_le_iff.mp hz
  exact ⟨wide right pos cap run hit yes,large left pos cap run hit yes⟩

end Past

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
