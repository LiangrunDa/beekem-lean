module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixBillOptimal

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

def base (m : Nat → Nat) (pq : PolyBound q) : Policies.Rules m q where
  size z := q z+1
  poly := pq.add (PolyBound.const 1)
  entry z _ j := ByRequest.Share.Paid.constant (through (m z) j)
  read z _ _ := ⟨fun _ ↦ ⟨_,q z+1⟩,fun _ ↦ rfl⟩
  fee := ⟨_,pq.add (PolyBound.const 1),fun _ _ _ _ _ _ _ ↦ le_rfl⟩

def low (m q : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  Restriction.price (through (m z) i) (Varying.positive q z) k i t ≤ d

def failure (m q : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  ¬ (Cuts.Full (Varying.positive q z) k i t ∧ low m q d z k i t)

variable (pm : PolyBound m) (pq : PolyBound q) (d : Nat)

noncomputable def menu := refineMenu pm pq (base m pq) d

variable {i : Slot (q z)} {t y : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (hit : Screen.Accept k i.val t)

include run hit in
theorem hits (sim : Follows t y) :
    (∃ a, Covers (((menu pm pq d).entry z k a).atLog y) (Varying.positive q z) k i t) ↔
      Cuts.Full (Varying.positive q z) k i t ∧ low m q d z k i t := by
  rw [menu,pair pm pq _ d sim]
  exact Restriction.prefix_iff run hit d

include run hit in
theorem uncovered_at :
    uncovered (menu pm pq d) z k i t ↔ failure m q d z k i t := by
  rw [uncovered_iff]
  constructor
  · rintro ⟨p,_,_,none⟩
    exact fun ok ↦ none ((hits pm pq d run hit (Survives.Position.follows p.val t)).mpr ok)
  intro no
  obtain ⟨p,mark⟩ := at_request run hit.2
  exact ⟨p,mark,Native.present_of_hit run hit,fun yes ↦
    no ((hits pm pq d run hit (Survives.Position.follows p.val t)).mp yes)⟩

theorem missed_iff : RealIff q (Many.someSlot (uncovered (menu pm pq d)))
    (Many.someSlot (failure m q d)) := by
  intro z k _ _ t run
  exact exists_congr fun _ ↦ and_congr_right fun hit ↦ uncovered_at pm pq d run hit

theorem serves : Serves (menu pm pq d) (low m q d) :=
  fun _ _ _ _ _ _ run hit yes full p _ ↦
    (hits pm pq d run hit (Survives.Position.follows p.val _)).mpr ⟨full,yes⟩

end Prefix

end Intervals

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
