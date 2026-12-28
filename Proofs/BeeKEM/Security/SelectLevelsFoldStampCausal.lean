module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampAgree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Origin
variable {v : BeeKEM.Sample (User m) P} {hh : 0 < h} {x : Draw P m q h}

theorem causal_keys (alloc : Allocated hh x v) (inj : Function.Injective (table x)) :
    Proximity.CausalKeys v.net v.seen := by
  intro i hi z hz j hj b p rot fresh path
  obtain ⟨d,atD⟩ := List.mem_iff_getElem?.mp hz
  have dst : IssuedAt v.net v.ops v.seen z.pk (.layer i d) := ⟨hi,z,atD,rfl⟩
  obtain ⟨a,src,route⟩ := route_lift alloc inj path dst
  have used : j+1 ∈ v.net.issued v.seen b := issued_succ_iff.mpr ⟨hj,.inr rot⟩
  have origin : IssuedAt v.net v.ops v.seen p (.person b (j+1)) :=
    ⟨used,by simp [Network.personal,fresh]⟩
  have same : a = .person b (j+1) := by
    cases a with
    | layer => exact layer_unique alloc inj src origin
    | spare => exact spare_unique alloc inj src origin
    | person c idx =>
      have place := Option.some.inj (Lineage.same_place alloc inj src origin)
      obtain ⟨rfl,eq⟩ := alloc.bound.injective hh (used_of_issued src.1)
        (used_of_issued used) place
      have up : v.net.isUpdate j = true := by
        cases he : v.net.msg j <;> simp [Network.isUpdate,he,Message.Rotates] at rot ⊢
      rw [Archive.entry,ite_eq_left up] at eq
      rw [Archive.entry_some eq]
  subst a
  have closed := v.net.dag.event_closed i
  have sub := v.net.dag.event_subset v.closed hi
  have honest : v.net.Honest v.keys v.ops (v.net.dag.atEvent i) := fun j mem ↦ v.honest j (sub mem)
  have localDst : IssuedAt v.net v.ops (v.net.dag.atEvent i) z.pk (.layer i d) :=
    ⟨mem_insert_self ..,z,atD,rfl⟩
  obtain ⟨_,first,_⟩ := (route.restrict closed honest localDst).route closed honest localDst
  exact (issued_succ_iff.mp first.1).1

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
