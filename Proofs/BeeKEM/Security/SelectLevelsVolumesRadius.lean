module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace VolumeBooks

open Volumes (pool possible localCrop narrow)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)
open Prefixes (onEligible)

variable {R : Nat → Nat} {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

open Finset

def payable (q h W r : Nat) :=
  ∃ b : Nat, q-1 ≤ b*r ∧ Biased.factor b r ≤ W ∧ h^r ≤ W

theorem radius_le {n h W r : Nat} (ok : payable n h W r) : r ≤ W := by
  obtain ⟨b,_,cap,_⟩ := ok
  unfold Biased.factor at cap
  exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by omega) _).trans cap)

noncomputable def radii (q h W : Nat) : Finset Nat := by
  classical
  exact (range (W+1)).filter (payable q h W)

theorem mem_radii {n h W r : Nat} : r ∈ radii n h W ↔ payable n h W r := by
  classical
  rw [radii,mem_filter]
  exact ⟨And.right,fun ok ↦ ⟨mem_range.mpr (Nat.lt_succ_of_le (radius_le ok)),ok⟩⟩

noncomputable def largest (q h W : Nat) := (radii q h W).sup id

theorem largest_le {n h W r : Nat} (ok : payable n h W r) :
    r ≤ largest n h W :=
  le_sup (f := id) (mem_radii.mpr ok)

theorem largest_payable {n h W : Nat} (one : payable n h W 1) :
    payable n h W (largest n h W) := by
  have live : (radii n h W).Nonempty := ⟨1,mem_radii.mpr one⟩
  obtain ⟨r,mem,eq⟩ := exists_mem_eq_sup (radii n h W) live id
  unfold largest
  rw [eq]
  exact mem_radii.mp mem

def ceiling (q : Nat → Nat) (J : IntervalBudget) (z : Nat) :=
  J.amount z + 2 * (2 * q z + 1)

theorem ceiling_poly (pq : PolyBound q) (J : IntervalBudget) :
    PolyBound (ceiling q J) :=
  J.poly.add ((PolyBound.const 2).mul (((PolyBound.const 2).mul pq).add (PolyBound.const 1)))

noncomputable def radius (q : Nat → Nat) (J : IntervalBudget) (z : Nat) :=
  largest (q z) (height q z) (ceiling q J z)

theorem within (q : Nat → Nat) (J : IntervalBudget) (z : Nat) :
    payable (q z) (height q z) (ceiling q J z) (radius q J z) := by
  apply largest_payable
  have le : height q z ≤ q z+2 := EditBudget.height_le _
  refine ⟨q z,?_,?_,?_⟩ <;> simp only [Nat.mul_one,Biased.factor,pow_one,ceiling] <;> omega

theorem maximal {r : Nat} {J : IntervalBudget}
    (paid : payable (q z) (height q z) (J.amount z) r) : r ≤ radius q J z := by
  obtain ⟨b,le,ok,cap⟩ := paid
  exact largest_le ⟨b,le,ok.trans (Nat.le_add_right ..),cap.trans (Nat.le_add_right ..)⟩

noncomputable def budget (pq : PolyBound q) (J : IntervalBudget) :
    EditBudget q (radius q J) := by
  choose b pay using fun z ↦ within q J z
  refine ⟨⟨b,fun z ↦ (pay z).1,?_⟩,?_⟩
  · obtain ⟨a,l,low⟩ := ceiling_poly pq J
    exact ⟨a,l,fun z hz ↦ (pay z).2.1.trans (low z hz)⟩
  obtain ⟨a,l,low⟩ := ceiling_poly pq J
  exact ⟨a,l,fun z hz ↦ (pay z).2.2.trans (low z hz)⟩

end VolumeBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
