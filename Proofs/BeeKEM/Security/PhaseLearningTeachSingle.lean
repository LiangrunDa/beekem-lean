module

public import Proofs.BeeKEM.Security.PhaseLearningTeachStable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open HeldOut (Trace)
open Pack (Profile)
open Pack.Block (ideal)

variable {P : Suite} {m q h k n w t B : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

variable (Y : Fin w → Trace m) (V : Nat → Profile P m q h B)
local notation "μ" => draws S m q h
local notation "ν" => law μ (uniform n)
local notation "τ" => ideal k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

variable {W : Nat} {C : Plan m q B W}
    {keys : KeysUsed m q B W} {pool : Set (Trace m)}
    {k G f A S} {a b : ℝ}

def capacity (m q B W : Nat) := B * (m+1 + (q+1)*W)

theorem full_count (m q B W : Nat) :
    (Finset.univ : KeysUsed m q B W).card = capacity m q B W := by
  simp [Pack.Feature.Cell,User,Wide.Slot,capacity]

theorem capacity_poly {m q B W : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B) (pw : PolyBound W) :
    PolyBound (fun z ↦ capacity (m z) (q z) (B z) (W z)) :=
  pb.mul ((pm.add (PolyBound.const 1)).add ((pq.add (PolyBound.const 1)).mul pw))

theorem Regular.of_pairwise (cut : Set (Draw P m q h))
    (rare : (μ).real cut ≤ b)
    (cap : (keys.card : ℝ) ≤ a)
    (stable : C.Stable)
    (one : ∀ x, x ∉ cut → ∀ y z, Steady q (τ (x,y)) (τ (x,z)))
    (live : ∀ x, x ∉ cut → ∀ y, τ (x,y) ∈ pool)
    (ok : C.Pairwise k keys pool pool) :
    Regular k G f A S C a b := by
  refine ⟨keys,pool,Prod.fst ⁻¹' cut,cap,?_,?_⟩
  · have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
    refine le_trans ?_ rare
    exact ENNReal.toReal_mono (measure_ne_top _ _) (first.measure_preimage_le _)
  refine Filter.Eventually.of_forall fun ω h ↦ ⟨live ω.1 h ω.2,?_⟩
  intro y score
  exact (stable.transfers (one ω.1 h ω.2 y)).mpr (ok _ (live ω.1 h y) score)

theorem Regular.of_compatible (stable : C.Stable)
    (one : ∀ x y z, Steady q (τ (x,y)) (τ (x,z)))
    (live : ∀ x y, τ (x,y) ∈ pool)
    (keep : ∀ v ∈ pool, Game.Accept k true v → C.keep v = true)
    (pairs : ∀ v ∈ pool, Game.Accept k true v → C.Compatible v (C.group v) pool k) :
    Regular k G f A S C (capacity m q B W) 0 :=
  of_pairwise (keys := Finset.univ) ∅ (by simp) (by rw [full_count]) stable
    (fun x _ ↦ one x) (fun x _ ↦ live x)
    (Plan.pairwise_of_compat (fun _ _ _ a _ ↦ Finset.mem_univ a) keep pairs)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
