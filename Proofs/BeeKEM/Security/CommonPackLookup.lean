module

public import Proofs.BeeKEM.Security.CommonPackBefore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h : Nat} {s i : Slot q} {M N : Mask m q}

theorem earlier {a : Address m q h} (lt : i < s) (prev : old i a) : old s a := by
  rcases a with u | ⟨r,l⟩ | ⟨r,l⟩
  · trivial
  · trivial
  · exact lt_trans (show r < i from prev) lt

theorem prior_slot {op : Nat} (pos : 0 < op) (le : op ≤ s.val) : Repeated.slot q op < s := by
  rw [Fin.lt_def,Repeated.slot_val (by omega : op ≤ q+1)]
  omega

theorem route_old (M : Mask m q) (hh : 0 < h) (tab : Table P m q h) (p : P.PK) :
    old i ((code m q h).symm (route M hh i tab p)) := by
  unfold route
  split
  · exact address_old ..
  · rw [Equiv.symm_apply_apply]
    trivial

variable (same : Before s M N) (hh : 0 < h) (fill : P.SK) (j : Slot q) (v : Input P n m q h)

local notation "x" => Prod.fst (Prod.fst (Prod.fst (Input.side v)))
local notation "tm" => Select.rebuild M j x (Input.pool v) (Input.frames v)
local notation "tn" => Select.rebuild N j x (Input.pool v) (Input.frames v)

include same

theorem Before.mark_eq {a : Address m q h} (prev : old s a) : M.mark a = N.mark a := by
  rcases a with u | ⟨r,l⟩ | ⟨r,l⟩
  · exact congrFun same.1 u
  · rfl
  · exact same.2 r prev

theorem Before.tab_eq {a : Address m q h} (prev : old s a) : tm a = tn a := by
  simp only [Select.rebuild,fromSlot,same.mark_eq prev]

theorem Before.search_eq (lt : i < s) (p : P.PK) :
    Select.search i (M.allow i) tm p = Select.search i (N.allow i) tn p := by
  unfold Select.search
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [usable_iff,usable_iff]
  dsimp only
  refine and_congr_right fun prev ↦ ?_
  have old := earlier lt prev
  rw [Mask.allow,Mask.allow,same.2 i lt,same.mark_eq old,same.tab_eq j v old]

theorem Before.eligible_eq (lt : i < s) : eligible M i tm = eligible N i tn := by
  funext p
  rw [eligible,eligible,same.search_eq j v lt p]

theorem Before.route_eq (lt : i < s) : route M hh i tm = route N hh i tn := by
  funext p
  rw [route,route,eligible,eligible,address,address,same.search_eq j v lt p]
  cases Select.search i (N.allow i) tn p <;> rfl

theorem Before.check {op : Nat} (pos : 0 < op) (le : op ≤ s.val) :
    Select.check M tm op = Select.check N tn op :=
  same.eligible_eq j v (prior_slot pos le)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
