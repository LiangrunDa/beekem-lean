module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawBook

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

namespace Limit

open Storage.Sampling (dense order errors_eq mem_success)

variable {z k u : Nat} {d : Target.Selectors m q} {t : Transcript (User (m z))}
    {D : Trials m q} {e : PublicEvent m} {R : Nat → Nat}

theorem count_poly (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) :
    PolyBound (fun z ↦ Storage.Sampling.count (m z) (q z) (L z)) := by
  have p := (pq.add (PolyBound.const 1)).mul (pm.add (PolyBound.const 1))
  exact (pL.add (PolyBound.const 1)).mul ((p.add p).add (PolyBound.const 1))

namespace Trials

variable (D : Trials m q) (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)

noncomputable def library : Library m q where
  size z := (q z+3) * (Storage.Sampling.count (m z) (q z) (L z) * D.width z)
  poly := (pq.add (PolyBound.const 3)).mul ((count_poly pm pq pL).mul D.poly)
  entry z a :=
    let j : Fin (q z+3) × Fin (Storage.Sampling.count (m z) (q z) (L z) * D.width z) := finProdFinEquiv.symm a
    Storage.Sampling.book (D.table z j.1.val) (L z) j.2

def Frequent (d : Target.Selectors m q) (L u z k : Nat) (t : Transcript (User (m z))) :=
  Fintype.card (D.seeds z k) ≤ L * (chances d u z k (D.table z k) t).card

theorem dense_iff (d : Target.Selectors m q) (r u z k : Nat) (t : Transcript (User (m z))) :
    D.Frequent d r u z k t ↔ dense (D.table z k) (order k (d z).2.2.1 t) r u := by
  have eq : chances d u z k (D.table z k) t =
      Storage.Sampling.success (D.table z k) (order k (d z).2.2.1 t) u := by
    ext a
    simp only [chances_iff,mem_success,errors_eq,Near]
  rw [Frequent,dense,eq]

theorem covers (cap : k ≤ q z+2) (ok : D.Frequent d (L z) u z k t) :
    ∃ j, Near d u z k ((D.library pm pq pL).entry z j) t := by
  have high : D.Frequent d (L z+1) u z k t :=
    Nat.le_trans ok (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨j,le⟩ := Storage.Sampling.covers (D.table z k) ((D.dense_iff d _ _ _ _ _).mp high)
  let v : Fin (q z+3) := ⟨k,Nat.lt_succ_of_le cap⟩
  refine ⟨finProdFinEquiv (v,j),?_⟩
  let f : Fin (q z+3) × Fin (Storage.Sampling.count (m z) (q z) (L z) * D.width z) →
      Storage.Table (m z) (q z) := fun a ↦ Storage.Sampling.book (D.table z a.1.val) (L z) a.2
  change Near d u z k (f (finProdFinEquiv.symm (finProdFinEquiv (v,j)))) t
  rw [Equiv.symm_apply_apply]
  exact le

end Trials

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
