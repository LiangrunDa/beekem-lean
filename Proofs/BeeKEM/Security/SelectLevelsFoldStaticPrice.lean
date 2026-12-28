module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticPass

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

open ByRequest.Share
open Separator
open Cuts (Full price)

variable (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)

noncomputable def paired : Book m q where
  size z := (q z+1) * Paired.width (m z) (q z) (L z)
  poly := (pq.add (PolyBound.const 1)).mul (Paired.poly pm pq pL)
  mask z j :=
    let a : Slot (q z) × Fin (Paired.width (m z) (q z) (L z)) := finProdFinEquiv.symm j
    Paid.item a.1 a.2

theorem paired_eq : (paired pm pq pL).rules pq = Paid.menu pm pq pL := rfl

def prices (pm : PolyBound m) (pq : PolyBound q) (L : Nat → Nat) :=
  CountTests.condition pm pq (CountTests.table m q L)

theorem event_eq (pm : PolyBound m) (pq : PolyBound q) (L : Nat → Nat) :
    Transfer.excluded (prices pm pq L) = Many.someSlot (CountTests.residual m q L) := by
  rw [prices,CountTests.excluded,CountTests.failure_eq]

theorem inclusion : RealSub q
    (Transfer.excluded (condition pq (rules pm pq ((paired pm pq pL).rules pq))))
    (Transfer.excluded (prices pm pq L)) := by
  rw [paired_eq,excluded,event_eq]
  rintro z k _ _ t run ⟨i,yes,miss⟩
  obtain ⟨p,_,found,no⟩ := (uncovered_iff (Paid.menu pm pq pL) i t).mp miss
  refine ⟨i,yes,?_⟩
  by_cases full : Full (Varying.positive q z) k i t
  · exact .inr ⟨found,full,(Cuts.total_le run yes full).trans (Density.touched_bound run yes),
      lt_of_not_ge fun low ↦ no (Paid.hit pm pq pL run yes full (L := L) low (record p.val t))⟩
  exact .inl ⟨found,full⟩

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
