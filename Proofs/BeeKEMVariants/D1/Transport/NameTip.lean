module

public import Proofs.BeeKEMVariants.D1.Transport.NameRun

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot

open Security

variable {U : Type} {g h : History U} {s : View} {i j : ℕ}
  {f : ℕ → Name U} {top : Option (Name U)}

def changeTop (top : Option (Name U)) : Option (Signal U) → Option (Name U)
  | none => top
  | some m => if m.clear then some m.id else none

def Top (f : ℕ → Name U) (g : History U) (s : View) (top : Option (Name U)) : Prop :=
  ∀ id, top = some id ↔ ∃ j, s = g.dag.atEvent j ∧ f j = id

theorem top_empty (g : History U) (f : ℕ → Name U) : Top f g ∅ none := by
  intro id
  constructor
  · intro eq
    cases eq
  rintro ⟨j, eq, _⟩
  have m : j ∈ (∅ : View) := by rw [eq]; exact Finset.mem_insert_self ..
  exact (Finset.notMem_empty _ m).elim

theorem Top.extend (ok : Top f g s top) (ext : g.Extends h) (sub : s ⊆ g.seen) :
    Top f h s top := by
  intro id
  rw [ok]
  constructor
  · rintro ⟨j, eq, name⟩
    have m : j ∈ s := by rw [eq]; exact Finset.mem_insert_self ..
    exact ⟨j, eq.trans (ext.atEvent (sub m)).symm, name⟩
  · rintro ⟨j, eq, name⟩
    have m : j ∈ s := by rw [eq]; exact Finset.mem_insert_self ..
    exact ⟨j, eq.trans (ext.atEvent (sub m)), name⟩

theorem top_iff (closed : g.dag.Closed s) (fresh : i ∉ s) :
    joined g s i = g.dag.atEvent j ↔ i = j ∧ s ⊆ g.dag.past i := by
  constructor
  · intro eq
    have hj : j ∈ joined g s i := by rw [eq]; exact Finset.mem_insert_self ..
    have hi : i ∈ g.dag.atEvent j := by
      rw [← eq]
      exact Finset.mem_union.mpr (.inr (Finset.mem_insert_self ..))
    have same : i = j := by
      rcases Finset.mem_union.mp hj with old | new
      · exact (fresh (g.dag.event_subset closed old hi)).elim
      · rcases Finset.mem_insert.mp hi with hit | first
        · exact hit
        · rcases Finset.mem_insert.mp new with hit | second
          · exact hit.symm
          · exact ((g.dag.ranked first).not_gt (g.dag.ranked second)).elim
    subst j
    refine ⟨rfl, fun k hk ↦ ?_⟩
    have mem : k ∈ g.dag.atEvent i := by
      rw [← eq]
      exact Finset.mem_union.mpr (.inl hk)
    exact (Finset.mem_insert.mp mem).resolve_left (by rintro rfl; exact fresh hk)
  · rintro ⟨rfl, sub⟩
    exact Finset.union_eq_right.mpr (sub.trans (Finset.subset_insert ..))

variable [LinearOrder U] {st ft : Ledger.State U} {r : Request U} {y : U}

theorem Top.step (ok : Top (address ft) st.hist (st.hist.inbox y) top)
    (valid : Ledger.Valid st) (later : Ledger.Progress (Ledger.step st r) ft) :
    Top (address ft) (Ledger.step st r).hist ((Ledger.step st r).hist.inbox y)
      (changeTop top (input st r y)) := by
  have ext := Ledger.step_extends st r
  unfold input
  cases hit : Head.Trace.touch st r y with
  | none =>
    rw [(Head.Trace.untouched hit).1]
    exact ok.extend ext (st.hist.sub y)
  | some j =>
    obtain ⟨known, fresh, eq, _⟩ := Head.Trace.touched hit
    have closed := ext.closed (st.hist.sub y) (st.hist.localClosed y)
    have name := address_stable (valid.step r) later known
    rw [eq]
    intro id
    simp only [Option.map_some, changeTop, signal, decide_eq_true_eq, top_iff closed fresh,
      and_assoc]
    split <;> rename_i cond <;> simp [cond, name]

end Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot
