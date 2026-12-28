module

public import Proofs.BeeKEM.Security.SelectLevelsActivityPlayer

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

namespace Exclusion

open Attention (Law Diffuse eligible mass)
open Finset

variable {W : Law m} {p r : PublicEvent m} {d : Target.Selectors m q}
    {I : Nat → PublicEvent m} {U : Nat → Nat}

def avoids (I : Nat → PublicEvent m) (U : Nat → Nat) : PublicEvent m :=
  fun z k t ↦ ∀ a ≤ U z, ¬ I a z k t

def rest (p : PublicEvent m) (I : Nat → PublicEvent m) (U : Nat → Nat) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ avoids I U z k t

def removed (p : PublicEvent m) (I : Nat → PublicEvent m) (U : Nat → Nat) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ ¬ avoids I U z k t

theorem diffuse (iso : Diffuse W d p) : Diffuse W d (rest p I U) :=
  iso.sub (fun _ _ _ h ↦ h.1)

theorem cut (pm : PolyBound m) (pq : PolyBound q)
    (iso : Diffuse W d p) (common : ∀ a, Admission.Common d (I a)) :
    ∃ U, Growing U ∧ ∀ R : Nat → Nat, (∀ z, R z ≤ U z) →
      UniformSmall (mass q W (removed p I R)) := by
  let f := fun a ↦ mass q W (fun z k t ↦ p z k t ∧ I a z k t)
  have small : ∀ a, UniformSmall (f a) := fun a ↦ iso.restrict pm pq (common a)
  obtain ⟨U,rise,all⟩ := slow_limit
    (fun n z k ↦ ∑ a ∈ range (n+1), f a z k)
    (fun n ↦ small_sum (f := f) _ fun a _ ↦ small a)
  refine ⟨U,rise,fun R le ↦ all.mono fun z k _ ↦ ?_⟩
  let j := clipped q z k
  refine le_trans ?_ ((W z j).exists_le
    (fun a t ↦ p z j t ∧ I a z j t) (range (U z+1)))
  apply (W z j).mono
  rintro t ⟨yes,no⟩
  unfold avoids at no
  push Not at no
  obtain ⟨a,low,mem⟩ := no
  exact ⟨a,mem_range.mpr (Nat.lt_succ_of_le (low.trans (le z))),yes,mem⟩

theorem score {F : Spot.Score m} (dom : ∀ z k, Spot.Dominated (F := F z k) (μ := W z k))
    (small : UniformSmall (mass q W (removed p I U))) (e : Amount) :
    Residual.Close (fun z k ↦ e z k + F z (clipped q z k) (p z (clipped q z k)))
      (fun z k ↦ e z k + F z (clipped q z k) (rest p I U z (clipped q z k))) := by
  unfold Residual.Close
  refine small.mono fun z k _ ↦ ?_
  let j := clipped q z k
  have union : p z j = fun t ↦ rest p I U z j t ∨ removed p I U z j t := by
    funext t
    apply propext
    simp only [rest,removed]
    tauto
  have add : F z j (p z j) =
      F z j (rest p I U z j) + F z j (removed p I U z j) := by
    conv =>
      lhs
      rw [union]
    exact (dom z j).1.2 _ _ (fun _ a b ↦ a.2 b.2)
  change ENNReal.ofReal |(e z k + F z j (p z j)) -
    (e z k + F z j (rest p I U z j))| ≤ _
  rw [add,← add_assoc,add_sub_cancel_left]
  exact (dom z j).2 _

end Exclusion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
