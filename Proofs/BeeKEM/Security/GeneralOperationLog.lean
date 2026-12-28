module

public import Proofs.BeeKEM.Security.GeneralPathArchive

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {g : DAG} {qs : List (Query U)} {all s : View}
  {x a : U} {i c k ctr o : Nat}

def operationLog (all : View) (qs : List (Query U)) : List (Query U) :=
  qs.filter fun q ↦ match q with
  | .update _ i | .challenge _ _ i => decide (i ∈ all)
  | .compromise _ s => decide (s ⊆ all)
  | _ => true

namespace operationLog

@[simp] theorem update :
    Query.update x i ∈ operationLog all qs ↔ Query.update x i ∈ qs ∧ i ∈ all := by
  simp [operationLog]

@[simp] theorem challenge :
    Query.challenge a ctr c ∈ operationLog all qs ↔ Query.challenge a ctr c ∈ qs ∧ c ∈ all := by
  simp [operationLog]

@[simp] theorem compromise :
    Query.compromise x s ∈ operationLog all qs ↔ Query.compromise x s ∈ qs ∧ s ⊆ all := by
  simp [operationLog]

theorem isUpdate (hi : i ∈ all) :
    IsUpdate (operationLog all qs) i ↔ IsUpdate qs i := by
  simp [IsUpdate, hi]

theorem latest (sub : s ⊆ all) :
    LatestAt g (operationLog all qs) s c i ↔ LatestAt g qs s c i := by
  unfold LatestAt
  by_cases hi : i ∈ s
  · simp only [isUpdate (sub hi)]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [isUpdate (sub hj)]
  · simp [hi]

theorem ctou_eq (sub : s ⊆ all) :
    ctou g (operationLog all qs) s = ctou g qs s := by
  ext j
  simp [ctou, latest sub]

theorem chain {f : Fin k → Nat} (closed : g.Closed all) (ho : o ∈ all)
    (pos : 0 < k) (up : UpdateChain g qs x f) (last : f ⟨k-1, by omega⟩ ∈ g.atEvent o) :
    UpdateChain g (operationLog all qs) x f :=
  ⟨fun r ↦ update.mpr ⟨up.present r, g.event_subset closed ho (up.before_end pos last r)⟩,
    up.ordered⟩

end operationLog

theorem BeePred.operations (safe : BeePred g k qs) (closed : g.Closed all) :
    BeePred g k (operationLog all qs) := by
  intro a ctr c hc x s hx o ho
  obtain ⟨hit, hi⟩ := operationLog.challenge.mp hc
  obtain ⟨logged, sub⟩ := operationLog.compromise.mp hx
  rw [operationLog.ctou_eq sub] at ho
  have mem := sub (ctou_seen ho).1
  rcases safe a ctr c hit x s logged o ho with fsu | pcs | cfs
  · obtain ⟨pos, f, up, first, last⟩ := fsu
    exact .inl ⟨pos, f, operationLog.chain closed mem pos up last, first, last⟩
  · obtain ⟨j, hu, before, after⟩ := pcs
    exact .inr (.inl ⟨j, operationLog.update.mpr ⟨hu, g.event_subset closed hi after⟩,
      before, after⟩)
  · obtain ⟨pos, f, up, last, first, concurrent⟩ := cfs
    exact .inr (.inr ⟨pos, f, operationLog.chain closed mem pos up last, last, first, concurrent⟩)

theorem PathReady.operations [DecidableEq U] {N : Network U P}
    (ready : PathReady N qs k c x) (all : View) : PathReady N (operationLog all qs) k c x := by
  intro u ne live s hx pos
  obtain ⟨logged, sub⟩ := operationLog.compromise.mp hx
  exact (ready u ne live s logged pos).imp_right fun ⟨j, hj, hu⟩ ↦
    ⟨j, hj, (operationLog.isUpdate (sub hj)).mpr hu⟩

end Proofs.BeeKEM.Security
