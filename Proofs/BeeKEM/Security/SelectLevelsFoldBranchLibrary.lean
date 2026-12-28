module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchLower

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork focus covers above)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

abbrev length (m q d : Nat) := Storage.Branch.length m q d

theorem length_poly (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound fun z ↦ length (m z) (q z) d := by
  simp only [length,Storage.Branch.length_eq]
  let x := pm.add (PolyBound.const 1)
  let y := pq.add (PolyBound.const 1)
  exact Phase.Learning.BatchFit.Many.Meter.pow_poly ((y.mul (x.mul y)).add (PolyBound.const 1)) d

abbrev Batch (m q : Nat → Nat) (d : Nat) :=
  ∀ z : Nat, Nat → Word (m z) (q z) d → Storage.Branch.ArrayAt (m z) (q z)

noncomputable def base (A : Batch m q d) (pm : PolyBound m) (pq : PolyBound q) : Library m q where
  size z := (q z+3) * (length (m z) (q z) d * (q z+1))
  poly := (pq.add (PolyBound.const 3)).mul ((length_poly pm pq d).mul (pq.add (PolyBound.const 1)))
  entry z j :=
    let a : Fin (q z+3) × Fin (length (m z) (q z) d * (q z+1)) := finProdFinEquiv.symm j
    let c : Fin (length (m z) (q z) d) × Slot (q z) := finProdFinEquiv.symm a.2
    A z a.1.val ((Fintype.equivFin _).symm c.1) c.2

noncomputable def library (A : Batch m q d) (pm : PolyBound m) (pq : PolyBound q) (R : Nat) :=
  (base A pm pq).extend (fun _ ↦ R) (Storage.width_poly pm pq R)

variable (A : Batch m q d) (pm : PolyBound m) (pq : PolyBound q)

theorem base_hit (cap : k ≤ q z+2) (w : Word (m z) (q z) d) (i : Slot (q z)) :
    ∃ j, (base A pm pq).entry z j = A z k w i := by
  let v : Fin (q z+3) := ⟨k,Nat.lt_succ_of_le cap⟩
  let s : Fin (length (m z) (q z) d) := Fintype.equivFin _ w
  refine ⟨finProdFinEquiv (v,finProdFinEquiv (s,i)),?_⟩
  simp only [base,v,s,Equiv.symm_apply_apply]

theorem hit (cap : k ≤ q z+2) (log : Timing.Actual t.dag t.log) (good : Screen.Accept k i.val t)
    (few : ∃ w, (defects (A z k w i) k i t).card ≤ R) :
    ∃ j, Storage.Matches ((library A pm pq R).entry z j) k i t := by
  obtain ⟨w,ok⟩ := few
  obtain ⟨j,eq⟩ := base_hit A pm pq cap w i
  exact (Storage.product_iff _ log good).mpr ⟨j,by rw [eq]; exact ok⟩

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
