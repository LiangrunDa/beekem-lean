module

public import Proofs.BeeKEM.PPT.Frontier.PilotFlag

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Live.Wide.Select

open Classical in
theorem unique_mean {M Q l n : Nat} (f : Fin l → Option (Mask M Q)) (F : Mask M Q)
    (A : Prop) (low : l < n) :
    (n : ℝ) * (Lottery.Retry.mean fun j : Fin n ↦
      if unique f j.val = some F ∧ A then (1 : ℝ) else 0) =
        if (∃ j, f j = some F) ∧ A then (1 : ℝ) else 0 := by
  have get (j : Fin n) (h : unique f j.val = some F) :
      ∃ i : Fin l, i.val = j.val ∧ New f i ∧ f i = some F := by
    by_cases hj : j.val < l
    · exact ⟨⟨j.val,hj⟩,rfl,(unique_some f ⟨j.val,hj⟩ F).mp h⟩
    simp only [unique,hj,dite_false,reduceCtorEq] at h
  rw [Lottery.Retry.mean,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt low).ne')]
  by_cases hit : (∃ j, f j = some F) ∧ A
  · rw [ite_eq_left hit]
    obtain ⟨⟨j,hj⟩,ha⟩ := hit
    let U := Finset.univ.filter (fun i ↦ f i = some F)
    have mem (i : Fin l) : i ∈ U ↔ f i = some F := by simp [U]
    have nonempty : U.Nonempty := ⟨j,(mem j).mpr hj⟩
    let i := U.min' nonempty
    have yes : f i = some F := (mem i).mp (U.min'_mem nonempty)
    have least (b : Fin l) (hb : f b = some F) : i ≤ b := U.min'_le b ((mem b).mpr hb)
    have first : New f i := fun b lt eq ↦ (least b (eq.trans yes)).not_gt lt
    rw [Finset.sum_eq_single_of_mem (i.castLE low.le) (Finset.mem_univ _)]
    · exact ite_eq_left ⟨(unique_some f i F).mpr ⟨first,yes⟩,ha⟩
    intro a _ ne
    refine ite_eq_right fun h ↦ ?_
    obtain ⟨b,eq,fresh,hb⟩ := get a h.1
    have same : b = i := le_antisymm
      (le_of_not_gt fun lt ↦ fresh i lt (yes.trans hb.symm)) (least b hb)
    exact ne (Fin.ext (eq.symm.trans (congrArg Fin.val same)))
  rw [ite_eq_right hit]
  refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ ?_
  obtain ⟨i,_,_,hi⟩ := get j h.1
  exact hit ⟨⟨i,hi⟩,h.2⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
