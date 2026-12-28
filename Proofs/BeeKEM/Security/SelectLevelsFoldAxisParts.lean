module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAxisLabel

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

namespace LocalTests

open Transfer (meet Classes)
open Transfer.Output (active Sub)
open Shape (High witness)
open Wide.Select.Meter (first_value)

variable {u v : Many.Test m q}

section
variable (pm : PolyBound m) (pq : PolyBound q) (j : Pinned.Choice (groups pm pq))

theorem on_conflict :
    Sub (active (meet u (branch pm pq j)) (fun z ↦ (j z).val = 0))
      (meet u (CountTests.denied m q)) :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ ⟨yes.1.1,yes.1.2.1,yes.1.2.2.mp yes.2⟩⟩

theorem on_free :
    Sub (active (meet u (branch pm pq j)) (fun z ↦ ¬ (j z).val = 0)) (meet u (free m q)) :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦
    ⟨yes.1.1,yes.1.2.1,not_not.mp (mt yes.1.2.2.mpr yes.2)⟩⟩

end

variable (x : Shape.Profile m q)

def priced (u : Many.Test m q) (x : Shape.Profile m q) :=
  meet u (witness (Shape.always x))

theorem affordable (b : Nat) :
    Past.affordable (active (priced u x) (fun z ↦ Shape.bill (x z) ≤ z^b)) := by
  refine ⟨fun z ↦ z^b,⟨b,0,fun _ _ ↦ le_rfl⟩,0,fun z k _ _ _ i t _ _ yes _ ↦ ?_⟩
  have low : Shape.bill (x z) ≤ z^b := yes.2
  have eq : some (Shape.tuple (Cuts.data (Varying.positive q z) k i t)) = some (x z) :=
    yes.1.2.2.2
  rw [← Option.some.inj eq,Shape.bill_eq] at low
  exact low

theorem clear (p : Nat → Prop) : Past.clear (active (priced u x) p) :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.1.2.2.1⟩

theorem on_tail (R : Nat → Nat) :
    Sub (active (priced u x) (fun z ↦ z^(R z) < Shape.bill (x z)))
      (meet u (witness (Shape.tail x R))) := by
  refine ⟨0,fun z k _ _ _ i t _ _ yes ↦ ⟨yes.1.1,yes.1.2.1,yes.1.2.2.1,?_⟩⟩
  rw [Shape.tail,ite_eq_left yes.2]
  exact yes.1.2.2.2

end LocalTests

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
