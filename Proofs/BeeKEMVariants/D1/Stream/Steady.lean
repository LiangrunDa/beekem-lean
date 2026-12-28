module

public import Proofs.BeeKEMVariants.D1.Stream.Order

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} [LinearOrder U] (fee : Note U Sig → ℕ) (sign : Sign U Sig)
    (y : U) (s : Ledger.State U) (q : State U Sig)

open Boundary Threshold
variable {i : ℕ} {r : Request U} {rs : List (Request U)} {x : U} {c : ℕ}

def Spared (g : History U) (x : U) : Prop :=
  ∀ j ∈ g.seen, target (g.event j) ≠ some x

omit [LinearOrder U] in
theorem Spared.before {g h : History U} (free : Spared h x) (ext : g.Extends h) :
    Spared g x := by
  intro j hj
  have good := free j (ext.seen hj)
  rw [ext.event j hj] at good
  exact good

theorem Spared.eligible {g : History U} {t : View}
    (free : Spared g x) (issued : Trace.Issued g)
    (known : i ∈ g.seen) (who : (g.event i).author = x)
    (sub : g.dag.atEvent i ⊆ t) (inside : t ⊆ g.seen) :
    Eligible g t x := by
  have empty : removals g.event t x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hj
    exact free j (inside mem) eq
  have old : Eligible g (g.dag.atEvent i) x := by
    refine eligible_iff.mpr ⟨who ▸ issued i known,?_⟩
    exact Finset.eq_empty_of_forall_notMem fun j mem ↦ by
      have got := removals_mono sub mem
      simp [empty] at got
  obtain ⟨⟨j,hj,eq⟩,_⟩ := eligible_adds.mp old
  exact eligible_adds.mpr ⟨⟨j,sub hj,eq⟩,empty⟩

theorem no_files {g : History U} {t : View}
    (eligible : Eligible g (joined g t i) (g.event i).author)
    (fresh : i ∉ t) (ready : g.dag.past i ⊆ t)
    (clean : target (g.event i) = none) (short : q.top.z.length ≤ 2) :
    (q.next sign y g t i).files = q.files := by
  by_cases past : t ⊆ g.dag.past i
  · exact (State.anchor sign y q past).1
  have clear : Clean g {i} := by intro j hj; rw [Finset.mem_singleton.mp hj,clean]
  have lost : q.top.lost g (joined g t i \ t) = ∅ := by
    rw [Frame.lost,ordinary_delta fresh ready,clear.targets_empty]
    rfl
  simp [State.next,State.compact,State.prepare,Frame.add,eligible,
    Frame.basis,past,lost,Frame.shift,Frame.rows,short]

end Proofs.BeeKEM.Variants.C1.Head.Fan
