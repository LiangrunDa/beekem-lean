module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoolResult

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

open Native.Pricing (Board)
open CountTests (Boards)

namespace Groups

variable {g : Score m} {R : Nat → Nat} {ε : Nat → ℝ≥0∞}

def opposite (F : Spot.Test m q) : Spot.Test m q where
  run z k t := ⟨!(F.run z k t).value,(F.run z k t).steps+1⟩
  cheap := by
    obtain ⟨_,p,le⟩ := F.cheap
    exact ⟨_,p.add (PolyBound.const 1),fun z k pos t len views ↦
      Nat.succ_le_succ (le z k pos t len views)⟩

def both (F H : Spot.Test m q) : Spot.Test m q where
  run z k t := ⟨(F.run z k t).value && (H.run z k t).value,
    (F.run z k t).steps+(H.run z k t).steps+1⟩
  cheap := by
    obtain ⟨_,p,le⟩ := F.cheap
    obtain ⟨_,r,fee⟩ := H.cheap
    exact ⟨_,(p.add r).add (PolyBound.const 1),fun z k pos t len views ↦ Nat.succ_le_succ
      (Nat.add_le_add (le z k pos t len views) (fee z k pos t len views))⟩

def keepRest (F : Spot.Test m q) (L : Limits) (pm : PolyBound m) (pq : PolyBound q) :=
  both F (opposite (cut F L pm pq))

theorem rest_eq (F : Spot.Test m q) (L : Limits) (pm : PolyBound m) (pq : PolyBound q) :
    FinalTests.event (keepRest F L pm pq) = rest F L := by
  funext z k t
  have eq := congrFun (congrFun (congrFun (cut_event F L pm pq) z) k) t
  simp only [keepRest,both,opposite,FinalTests.event,EndFilter.scored,rest,inside,
    Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true] at eq ⊢
  apply propext
  have iff := eq.to_iff
  tauto

def score (g : Score m) (p : PublicEvent m) : Amount := fun z k ↦ g z k (p z k)

def Tests (g : Score m) (q : Nat → Nat) :=
  ∀ F : Spot.Test m q, WindowSmall q (score g (FinalTests.event F))

def Grouped (g : Score m) (q : Nat → Nat) :=
  ∀ (F : Spot.Test m q) (L : Limits) (d : Target.Selectors m q) (G : Grouping m q),
    WindowSmall q (variation d (rest F L) G g)

theorem Tests.variation_small (all : Tests g q) (add : ∀ z k, Additive (g z k))
    (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q) :
    WindowSmall q (variation d (FinalTests.event F) G g) := by
  obtain ⟨_,sa,le⟩ := all (select d G F g true)
  obtain ⟨_,sb,hi⟩ := all (select d G F g false)
  refine ⟨_,sa.add sb,?_⟩
  intro z k pos cap
  rw [variation_eq d G F g (add z k)]
  exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (le z k pos cap) (hi z k pos cap)))

theorem Tests.grouped (all : Tests g q) (pm : PolyBound m) (pq : PolyBound q)
    (add : ∀ z k, Additive (g z k)) : Grouped g q := by
  intro F L d G
  rw [← rest_eq F L pm pq]
  exact all.variation_small add d G _

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
