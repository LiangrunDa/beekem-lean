module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceWords

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}
variable {e f : ℕ → Fin Q}

theorem label_eq (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed s) (hi : i ∈ s)
    (same : ∀ j ∈ s, e j = f j)
    (lo : 0 < k) (top : k < 2*((tr.base n).book i).n) :
    D1Path.label (rename (Address.symbol tr.flags e) (((tr.base n).book i).nodes k)) =
    D1Path.label (rename (Address.symbol tr.flags f) (((tr.base n).book i).nodes k)) := by
  have seen := sub hi
  have fit := (tr.sound n le).cat i seen
  have within := (tr.base n).state.hist.dag.event_subset closed hi
  by_cases p : k < ((tr.base n).book i).n
  · have inner : k ∈ parents ((tr.base n).book i).n := Finset.mem_Ico.mpr ⟨lo,p⟩
    obtain ⟨j,hj,dirty,eq⟩ := shared tr le seen inner
    obtain ⟨q,born,built⟩ := born_node tr le (sub (within hj)) dirty
    rw [eq,built]
    simp only [rename,D1Path.label,Address.symbol,names,Sum.map_inr,Address.node_eq born,
      same j (within hj)]
  have leaf : k ∈ leaves ((tr.base n).book i).n :=
    Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt p,top⟩
  obtain ⟨u,shape⟩ := fit.atomic k leaf
  obtain ⟨j,hj,rfl⟩ := (fit.exacts u).mp ⟨k,leaf,(fit.leaf_dep leaf).mpr shape⟩
  have mem := within (roster_sub _ _ hj)
  rw [shape]
  exact congrArg (fun b : Fin Q ↦ Sum.inl b.val) (same j mem)

theorem table_eq (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed s)
    (same : ∀ j ∈ s, e j = f j) :
    headTable tr e n s = headTable tr f n s ∧ edges tr e n s = edges tr f n s ∧
    (alive tr n s).image e = (alive tr n s).image f := by
  refine ⟨Finset.image_congr ?_,Finset.image_congr ?_,Finset.image_congr ?_⟩
  · intro i hi
    have pos := (dirty_in tr le (sub hi)).2.1
    exact Prod.ext (same i hi) (label_eq tr le sub closed hi same (k := 1)
      (by decide) (by omega))
  · intro v hv
    obtain ⟨hi,dirty⟩ := Finset.mem_sigma.mp hv
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp ((dirty_in tr le (sub hi)).1 dirty)
    exact Prod.ext (congrArg (fun b ↦ parent M b v.2) (same _ hi))
      (Prod.ext (label_eq tr le sub closed hi same (k := 2*v.2) (by omega) (by omega))
        (label_eq tr le sub closed hi same (k := 2*v.2+1) (by omega) (by omega)))
  intro i hi
  exact same _ (Finset.mem_filter.mp hi).1

theorem append_only (early : j ≤ n) (le : n ≤ Q)
    {orders : Fin M → Fin Q → List ℕ} (sched : D1Access.Schedules tr orders n)
    (pos : 0 < Q) (x : Fin M) :
    let old := D1Access.positions tr orders j pos x
    let now := D1Access.positions tr orders n pos x
    let before := inbox tr j x
    let after := inbox tr n x
    headTable tr old j before ⊆ headTable tr now n after ∧
    edges tr old j before ⊆ edges tr now n after ∧
    (alive tr j before).image old ⊆ (alive tr n after).image now := by
  intro old now before after
  have stable : ∀ i ∈ before, old i = now i := fun _ h ↦
    (D1Access.stable le (sched x) pos early h).symm
  have sub := (tr.base j).state.hist.sub x
  obtain ⟨heads,nodes,leaves⟩ := table_eq tr (early.trans le) sub
    ((tr.base j).state.hist.localClosed x) stable
  unfold before inbox
  rw [heads,nodes,leaves]
  exact retains tr now early le sub ((tr.later early le).hist.inbox x)

end BeeKEMVariants.Dynamic.Space

end
