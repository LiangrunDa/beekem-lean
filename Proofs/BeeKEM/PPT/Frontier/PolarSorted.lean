module

public import Proofs.BeeKEM.PPT.Frontier.PolarTuples

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar.Tuples

open Finset Classical

theorem sorted_sum (Q d N : Nat) (wide : (Q+1)^d ≤ N) (f : Finset Nat → ℝ) :
    (∑ j : Fin N, if j.val < (Q+1)^d ∧ StrictMono (digits Q d j.val)
      then f (Finset.univ.image (digits Q d j.val)) else 0) =
      ∑ u ∈ (Finset.range (Q+1)).powersetCard d, f u := by
  rw [← sum_filter]
  refine sum_bij (fun j _ ↦ univ.image (digits Q d j.val)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    have mono := (mem_filter.mp hj).2.2
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos Q))
    rw [card_image_of_injective _ mono.injective,card_univ,Fintype.card_fin]
  · intro i hi j hj eq
    obtain ⟨li,mi⟩ := (mem_filter.mp hi).2
    obtain ⟨lj,mj⟩ := (mem_filter.mp hj).2
    have same : digits Q d i.val = digits Q d j.val := by
      rw [← mi.range_inj_of_wellFoundedLT mj,← Set.image_univ,← Set.image_univ,
        ← coe_univ,← coe_image,← coe_image,eq]
    have codes : (⟨i.val,li⟩ : Fin ((Q+1)^d)) = ⟨j.val,lj⟩ := by
      apply finFunctionFinEquiv.symm.injective
      exact funext fun k ↦ Fin.ext (congrFun same k)
    exact Fin.ext (congrArg (@Fin.val ((Q+1)^d)) codes)
  · intro u hu
    obtain ⟨sub,num⟩ := mem_powersetCard.mp hu
    let y : Fin d → Fin (Q+1) := fun i ↦
      ⟨u.orderEmbOfFin num i,mem_range.mp (sub (u.orderEmbOfFin_mem num i))⟩
    let j := (finFunctionFinEquiv y).castLE wide
    have val : digits Q d j.val = u.orderEmbOfFin num := by
      funext i
      change (finFunctionFinEquiv.symm (finFunctionFinEquiv y) i).val = _
      rw [Equiv.symm_apply_apply]
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,(finFunctionFinEquiv y).isLt,?_⟩,?_⟩
    · rw [val]
      exact (u.orderEmbOfFin num).strictMono
    rw [val,u.image_orderEmbOfFin_univ num]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar.Tuples
