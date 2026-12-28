module

public import Proofs.BeeKEM.Security.CommonRouteMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (j : Slot q) (tab : Table P m q h) {p : P.PK}

theorem trimmed (i : Index m q h) : trim j i ≤ i := by
  let a := (code m q h).symm i
  by_cases ok : old j a
  · rw [trim, limit_of_old _ ok, Equiv.apply_symm_apply]
  · have eq : limit j a = init 0 := by
      unfold a at ok ⊢
      generalize (code m q h).symm i = b at ok ⊢
      rcases b with u | ⟨t,l⟩ | ⟨t,l⟩
      · exact (ok trivial).elim
      · exact (ok trivial).elim
      · exact ite_eq_right ok
    rw [trim, eq]
    exact Nat.zero_le _

theorem minimum (mem : p ∈ List.ofFn (prior j tab)) (i : Index m q h)
    (equal : prior j tab i = p) : recipient j tab p ≤ i := by
  refine (trimmed j _).trans ?_
  rw [Wide.lookup, dite_eq_left mem]
  by_contra! lt
  have before : i.val < (List.ofFn (prior j tab)).findIdx (· == p) := lt
  have absent := List.not_of_lt_findIdx before
  rw [List.getElem_ofFn, show prior j tab ⟨i.val, _⟩ = p from equal] at absent
  simp at absent

theorem address_all (mem : p ∈ List.ofFn (prior j tab)) :
    address j (fun _ ↦ true) tab p = recipient j tab p := by
  let i := recipient j tab p
  let eligible := usable j (fun _ ↦ true) tab p
  let ids := List.ofFn (id : Index m q h → Index m q h)
  have len : i.val < ids.length := by simp [ids]
  have isFirst : ids.findIdx eligible = i.val := by
    refine (List.findIdx_eq len).mpr ⟨?_, ?_⟩
    · rw [show ids[i.val] = i by simp [ids]]
      exact (usable_iff ..).mpr ⟨recipient_old _ _ _,rfl,recipient_eq j tab mem⟩
    · intro a lt
      apply Bool.eq_false_iff.mpr
      intro got
      obtain ⟨old,_,same⟩ := (usable_iff ..).mp got
      have good := minimum j tab mem (ids[a]'(lt.trans len))
        (by rw [prior, limit_of_old _ old, same])
      simp only [ids, List.getElem_ofFn, id_eq] at good
      exact (not_lt_of_ge good) lt
  have hit : search j (fun _ ↦ true) tab p = some i := by
    change ids.find? eligible = some i
    rw [List.find?_eq_getElem?_findIdx, isFirst, List.getElem?_eq_getElem len]
    simp [ids]
  rw [address, hit]

theorem shuffle_all (i : Index m q h) :
    shuffle j (fun _ ↦ true) tab i = i := by
  change reindex _ _ _ _ = _
  rw [reindex, exchange]
  split
  next hit => rw [address_all j tab hit, Equiv.swap_self]; rfl
  next => rfl

theorem off_row (M : Mask m q) (x : Draw P m q h) (off : M.row j = false) :
    (recoinAll M.allow x).2 j = x.2 j := by
  have eq : M.allow (h := h) j = fun _ ↦ true := by
    funext a
    simp [Mask.allow, off]
  change rotate (shuffle j (M.allow j) (table x)) (x.2 j) = x.2 j
  rw [eq]
  refine Prod.ext rfl ?_
  funext l
  refine Prod.ext rfl ?_
  funext a
  exact congrArg ((x.2 j).2 l).2 (shuffle_all j (table x) a)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
