module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMinorityCriterion

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

open Finset Opposing

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}

def readCost (m q : Nat → Nat) (b z : Nat) :=
  Encoder.fee (m z) (q z) (m z+1+q z) (Policy.sepFee (m z) (q z) (budget q b z))

theorem readCost_poly (pm : PolyBound m) (pq : PolyBound q) (b : Nat) :
    PolyBound (readCost m q b) :=
  Encoder.fee_poly pm pq ((pm.add (PolyBound.const 1)).add pq)
    (Policy.sep_poly pm pq (budget_poly pq b))

theorem simple_of_hit (W : Law m) (d : Target.Selectors m q)
    {z k b e : Nat} (c : Pool m q b z) (large : 2 ≤ z^e)
    (fee : readCost m q b z ≤ budget q e z) (x : Transcript (User (m z)) → Prop)
    (cover : ∀ t, x t → serves d z k c.val t) : Simple W d e z k x := by
  let D := Policy.separate c.val.read
  have off (t) (yes : x t) : D.invert (Varying.positive q z) k (d z).2.2.1 t = ∅ :=
    Policy.unchanged c.val.read (cover t yes)
  refine ⟨_,_,D,Policy.separate_steps c.val.read c.property,fee,?_,?_⟩
  · intro t mem
    rw [Encoder.consistent,off t mem]
    exact disjoint_empty_left _
  have empty : disputed W d z k x D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i h
    obtain ⟨t,yes,invert⟩ := (members _ _ _ _ h).1
    rw [off t yes] at invert
    exact notMem_empty _ invert
  simpa only [empty,card_empty,Nat.zero_add,pow_one] using large

theorem Local.few (ok : Local W d) (pm : PolyBound m) (pq : PolyBound q) :
    FewConflicts W d := by
  intro a
  obtain ⟨b,l,each⟩ := ok a
  obtain ⟨c,n,pay⟩ := readCost_poly pm pq b
  let e := max 1 (max b c)
  refine ⟨e,max 2 (max l n),fun z hz k pos le x sub large ↦ ?_⟩
  have one : 1 ≤ z := by omega
  have big : 2 ≤ z^e := by
    exact (show 2 ≤ z^1 from by rw [pow_one]; omega).trans
      (Nat.pow_le_pow_right one (le_max_left 1 (max b c)))
  have enough : readCost m q b z ≤ budget q e z :=
    (pay z (by omega)).trans ((Nat.pow_le_pow_right one (by unfold e; omega)).trans
      (Nat.le_add_left _ _))
  rw [← Nat.cast_pow] at large
  obtain ⟨f,high⟩ := each z (by omega) k pos le x sub large
  let y := fun t ↦ x t ∧ serves d z k f.val t
  refine ⟨y,fun _ h ↦ h.1,?_,simple_of_hit W d f big enough y (fun _ h ↦ h.2)⟩
  rw [Nat.cast_pow] at high
  have power := pow_le_pow_right₀ (by exact_mod_cast one : (1:ℝ≥0∞) ≤ z)
    (show b ≤ e by unfold e; omega)
  exact high.trans_le (mul_le_mul_left power _)

theorem few_iff_local (pm : PolyBound m) (pq : PolyBound q) :
    FewConflicts W d ↔ Local W d :=
  ⟨FewConflicts.local_of,fun ok ↦ ok.few pm pq⟩

theorem few_iff_visible {cost : PublicEvent m → Nat → Nat → ℝ≥0∞}
    (cmp : Compares q bits W cost) (pm : PolyBound m) (pq : PolyBound q) :
    FewConflicts W d ↔ Visible bits d cost :=
  (few_iff_local pm pq).trans ((visible_iff cmp).trans (detectable_iff_local pq)).symm

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
