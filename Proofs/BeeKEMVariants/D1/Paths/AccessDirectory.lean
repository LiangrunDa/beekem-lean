module

public import Proofs.BeeKEMVariants.D1.Paths.AccessName

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Head.LocalName D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
variable {d : Directory Q M} {order : Fin Q → List ℕ}

def Directory.feed (d : Directory Q M) (items : List (Label M × Fin Q)) :=
  items.foldl (fun a p ↦ a.insert p.1 p.2) d

noncomputable section
def entryAt (tr : Trace Q M α β γ A) (e : ℕ → Fin Q) (n i : ℕ) :=
  (Head.LocalName.address (tr.base n).state i,e i)

theorem Indexed.feed (ok : Indexed tr e n ids d) (le : n ≤ Q) (xs : List ℕ)
    (sub : ids ∪ xs.toFinset ⊆ (tr.base n).state.hist.seen) :
    Indexed tr e n (ids ∪ xs.toFinset) (d.feed (xs.map (entryAt tr e n))) := by
  induction xs generalizing ids d with
  | nil =>
    rw [List.toFinset_nil,Finset.union_empty]
    exact ok
  | cons i xs ih =>
    rw [List.toFinset_cons,Finset.union_insert] at sub ⊢
    have first := ok.insert le (i := i)
      ((Finset.insert_subset_insert i (Finset.subset_union_left ..)).trans sub)
    rw [← Finset.insert_union] at sub ⊢
    exact ih first sub

theorem Indexed.later (ok : Indexed tr e q.val ids d)
    (sub : ids ⊆ (tr.base q.val).state.hist.seen) :
    Indexed tr e (q.val+1) ids d := by
  refine ⟨ok.size,?_⟩
  intro j hj
  rw [address_stable (tr.sound q.val q.isLt.le).valid (tr.later q.val.le_succ q.isLt)
    (sub hj)]
  exact ok.found j hj

def directory (tr : Trace Q M α β γ A) (e : ℕ → Fin Q) (order : Fin Q → List ℕ) :
    ℕ → Directory Q M
  | 0 => .empty Q M
  | n+1 =>
    let old := directory tr e order n
    if h : n < Q then old.feed ((order ⟨n,h⟩).map (entryAt tr e (n+1))) else old

theorem directory_step (tr : Trace Q M α β γ A) (e : ℕ → Fin Q) (order : Fin Q → List ℕ)
    (q : Fin Q) : directory tr e order (q.val+1) =
      (directory tr e order q.val).feed ((order q).map (entryAt tr e (q.val+1))) := by
  rw [directory,dite_eq_left q.isLt]

theorem indexed (e : ℕ → Fin Q) (le : n ≤ Q) (sched : Schedule tr x order n) :
    Indexed tr e n ((tr.base n).state.hist.inbox x) (directory tr e order n) := by
  induction n with
  | zero =>
    refine ⟨Array.size_replicate,?_⟩
    intro j mem
    rw [Trace.base,tr.start] at mem
    exact (Finset.notMem_empty j mem).elim
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have old := ih b.isLt.le (fun q lt ↦ sched q (lt.trans n.lt_succ_self))
    have valid := old.later (q := b) ((tr.base n).state.hist.sub x)
    have inc := (tr.later n.le_succ le).hist.inbox x
    have eq : (tr.base n).state.hist.inbox x ∪ (order b).toFinset =
        (tr.base (n+1)).state.hist.inbox x := by
      rw [(sched b n.lt_succ_self).listed,gap,Finset.union_sdiff_of_subset inc]
    have sub := (tr.base (n+1)).state.hist.sub x
    rw [← eq] at sub ⊢
    rw [show n+1 = b.val+1 from rfl,directory_step]
    exact valid.feed le (order b) sub

end
end BeeKEMVariants.Dynamic.D1Access
