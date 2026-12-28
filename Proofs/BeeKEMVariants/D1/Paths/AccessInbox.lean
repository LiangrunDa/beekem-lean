module

public import Proofs.BeeKEMVariants.D1.Paths.AccessApply

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}

def Site.feed (s : Site Q M α γ) (x : Fin M) (xs : List (Packet Q M α γ)) :=
  xs.foldl (fun t p ↦ t.applyOne x p) s

noncomputable section

theorem Stored.feed (ok : Stored tr e n x ids s)
    (le : n ≤ Q) (unique : Address.Distinct e (tr.base n).state.hist.seen)
    (zero : (e 0).val = 0) (xs : List ℕ)
    (sub : ids ∪ xs.toFinset ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed (ids ∪ xs.toFinset))
    (order : xs.Pairwise (fun a j ↦ j ∉ (tr.base n).state.hist.dag.past a)) :
    Stored tr e n x (ids ∪ xs.toFinset) (s.feed x (xs.map (item tr e n))) := by
  induction xs generalizing s ids with
  | nil => simpa only [List.toFinset_nil,Finset.union_empty,Site.feed,List.map_nil,List.foldl_nil]
      using ok
  | cons a xs ih =>
    rw [List.toFinset_cons,Finset.union_insert] at sub closed ⊢
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    have here : a ∈ insert a (ids ∪ xs.toFinset) := Finset.mem_insert_self ..
    have small : insert a ids ⊆ (tr.base n).state.hist.seen :=
      (Finset.insert_subset_insert a (Finset.subset_union_left ..)).trans sub
    have restricted : Address.Distinct e (insert a ids) :=
      fun j hj l hl ↦ unique _ (small hj) _ (small hl)
    have past : (tr.base n).state.hist.dag.past a ⊆ ids := by
      intro j seen
      rcases Finset.mem_insert.mp (closed a here seen) with eq | other
      · subst j
        exact ((tr.base n).state.hist.dag.ranked seen).false.elim
      exact (Finset.mem_union.mp other).resolve_right
        (fun mem ↦ first j (List.mem_toFinset.mp mem) seen)
    obtain ⟨b,pub⟩ := origin (tr := tr) le (sub here)
    have next := pub.install ok restricted zero past
    rw [← Finset.insert_union] at sub closed ⊢
    exact ih next sub closed tail

variable (tr) (e : ℕ → Fin Q)

def localAt (n : ℕ) (x : Fin M) (xs : List ℕ) :=
  (Site.start Q M α γ).feed x (xs.map (item tr e n))

theorem seeded (le : n ≤ Q) (unique : Address.Distinct e (tr.base n).state.hist.seen)
    (zero : (e 0).val = 0) {xs : List ℕ}
    (topo : Boundary.Topo (tr.base n).state.hist.dag ((tr.base n).state.hist.inbox x) xs) :
    Stored tr e n x ((tr.base n).state.hist.inbox x) (localAt tr e n x xs) := by
  have eq : ∅ ∪ xs.toFinset = (tr.base n).state.hist.inbox x := by
    rw [Finset.empty_union,topo.listed]
  have sub := (tr.base n).state.hist.sub x
  have closed := (tr.base n).state.hist.localClosed x
  rw [← eq] at sub closed
  have made := (empty_site tr e n x).feed le unique zero xs sub closed topo.order
  rw [eq] at made
  exact made

end
end BeeKEMVariants.Dynamic.D1Access
