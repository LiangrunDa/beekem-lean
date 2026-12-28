module

public import Proofs.BeeKEMVariants.D1.Stream.Limits

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M i n : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

open Head.Fan

def Sequential (g : Variants.C1.History (Fin M)) : Prop :=
  ∀ i ∈ g.seen, OrderedAt g i

theorem no_fork (h : Variants.C1.History (Fin M)) (seq : Sequential h)
    {s : View} (sub : s ⊆ h.seen) (closed : h.dag.Closed s) :
    ¬ h.dag.Fork s := by
  intro fork
  let i := s.max' fork.1
  have mem : i ∈ s := Finset.max'_mem _ _
  refine fork.2 i mem (Finset.Subset.antisymm ?_ (h.dag.event_subset closed mem))
  intro j hj
  rcases seq i (sub mem) j (sub hj) with keep | later
  · exact keep
  rcases Finset.mem_insert.mp later with eq | prior
  · exact Finset.mem_insert.mpr (.inl eq.symm)
  exact ((h.dag.ranked prior).not_ge (Finset.le_max' _ _ hj)).elim

theorem sequential_before {g h : Variants.C1.History (Fin M)}
    (seq : Sequential h) (ext : g.Extends h) : Sequential g := by
  intro i hi j hj
  have cmp := seq i (ext.seen hi) j (ext.seen hj)
  rw [ext.atEvent hi,ext.atEvent hj] at cmp
  exact cmp

theorem single (le : n ≤ Q) (seq : Sequential (tr.base n).state.hist)
    (prior : q.val ≤ n) (a : Variants.C1.Event (Fin M)) :
    ¬forked tr q a := by
  have small := sequential_before seq (tr.later prior le).hist
  rw [← tr.old] at small
  let g := (tr.idx q).state.hist
  exact no_fork g small (g.sub a.author) (g.localClosed _)

theorem sequential_clear (le : n ≤ Q) (seq : Sequential (tr.base n).state.hist)
    (group : Word) (tags : Tags M) :
    billed (tr.base n).state tr.anchor group tags (allPapers tr n) = 0 := by
  rw [invoice tr le]
  exact Finset.sum_eq_zero (fun i hi ↦ ordered_free tr le group tags (seq i hi))

end BeeKEMVariants.Dynamic.D1Wire.Meta
end
