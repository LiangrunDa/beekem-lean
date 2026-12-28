module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSplitBillRows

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

def low (m q : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  Cuts.firstCost (Varying.positive q z) k i t ≤ z^d ∧ rowBill (Varying.positive q z) k i t ≤ d

variable (pm : PolyBound m) (pq : PolyBound q) (d : Nat)

noncomputable def base : Policies.Rules m q where
  size z := (q z+1) * FilterBook.count (m z) (z^d)
  poly := (pq.add (PolyBound.const 1)).mul
    (FilterBook.count_poly pm (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩)
  entry z _ a :=
    let e : Slot (q z) × Fin (FilterBook.count (m z) (z^d)) := finProdFinEquiv.symm a
    ByRequest.Share.Paid.constant (Restriction.front e.1 (FilterBook.book (m z) (z^d) e.2))
  read z _ _ := ⟨fun _ ↦ ⟨_,q z+1⟩,fun _ ↦ rfl⟩
  fee := ⟨_,pq.add (PolyBound.const 1),fun _ _ _ _ _ _ _ ↦ le_rfl⟩

noncomputable def menu := refineMenu pm pq (base pm pq d) d

variable {i : Slot (q z)} {t y : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (hit : Screen.Accept k i.val t)

include run hit in
theorem hits (sim : Follows t y) (first : Cuts.firstCost (Varying.positive q z) k i t ≤ z^d) :
    (∃ a, Covers (((menu pm pq d).entry z k a).atLog y) (Varying.positive q z) k i t) ↔
      Cuts.Full (Varying.positive q z) k i t ∧ rowBill (Varying.positive q z) k i t ≤ d := by
  rw [menu,pair pm pq _ d sim,← Restriction.split_iff run hit first d]
  constructor
  · rintro ⟨a,C,yes⟩
    let e : Slot (q z) × Fin (FilterBook.count (m z) (z^d)) := finProdFinEquiv.symm a
    exact ⟨e.1,e.2,C,yes⟩
  rintro ⟨j,a,C,yes⟩
  refine ⟨finProdFinEquiv (j,a),C,?_⟩
  simp only [base,Equiv.symm_apply_apply]
  exact yes

theorem serves : Serves (menu pm pq d) (low m q d) :=
  fun _ _ _ _ _ _ run hit yes full p _ ↦
    (hits pm pq d run hit (Survives.Position.follows p.val _) yes.1).mpr ⟨full,yes.2⟩

def joint (m q : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  Prefix.joint m q d z k i t ∨ low m q d z k i t

include pm pq in
theorem combine_serves : ∃ B : Policies.Rules m q, Serves B (joint m q d) := by
  have first := (static_menu pm pq (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩).either
    (Prefix.serves pm pq d)
  exact ⟨_,first.either (serves pm pq d)⟩

end Split

end Intervals

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
