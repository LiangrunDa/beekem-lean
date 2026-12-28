module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceGraph

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

variable (e : ℕ → Fin Q)

theorem used (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed s) (hi : i ∈ s)
    (lo : 0 < k) (top : k < 2*((tr.base n).book i).n) :
    Uses ((alive tr n s).image e) (edges tr e n s)
      (rename (Address.symbol tr.flags e) (((tr.base n).book i).nodes k)) := by
  have seen := sub hi
  have fit := (tr.sound n le).cat i seen
  have within := (tr.base n).state.hist.dag.event_subset closed hi
  induction bound : 2*((tr.base n).book i).n-k using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    by_cases p : k < ((tr.base n).book i).n
    · have inner : k ∈ parents ((tr.base n).book i).n := Finset.mem_Ico.mpr ⟨lo,p⟩
      obtain ⟨j,hj,dirty,eq⟩ := shared tr le seen inner
      obtain ⟨q,born,built⟩ := born_node tr le (sub (within hj)) dirty
      obtain ⟨u,shape⟩ := fit.wired k inner
      have data := Node.fork.inj (shape.symm.trans (eq.trans built))
      rw [shape,rename,data.1,Address.symbol,names,Sum.map_inr,Address.node_eq born,Uses]
      refine ⟨?_,ih _ (by omega) (by omega) (by omega) rfl,
        ih _ (by omega) (by omega) (by omega) rfl⟩
      apply Finset.mem_image.mpr
      exact ⟨⟨j,k⟩,Finset.mem_sigma.mpr ⟨within hj,dirty⟩,by
        rw [data.2.1,data.2.2]; rfl⟩
    have leaf : k ∈ leaves ((tr.base n).book i).n :=
      Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt p,top⟩
    obtain ⟨u,shape⟩ := fit.atomic k leaf
    obtain ⟨j,hj,rfl⟩ := (fit.exacts u).mp ⟨k,leaf,(fit.leaf_dep leaf).mpr shape⟩
    obtain ⟨v,hit⟩ := Roster.mem_roster.mp hj
    obtain ⟨mem,row,_,_⟩ := Roster.address_row hit
    rw [shape]
    have live : j ∈ alive tr n s := Finset.mem_filter.mpr ⟨within mem,by rw [row]; rfl⟩
    exact ⟨e j,Finset.mem_image_of_mem e live,rfl⟩

def root (n i : ℕ) := rename (Address.symbol tr.flags e) (((tr.base n).book i).nodes 1)

theorem roots (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed s) (hi : i ∈ s) :
    Uses ((alive tr n s).image e) (edges tr e n s) (root tr e n i) :=
  used tr e le sub closed hi (by decide) (by
    have pos := (dirty_in tr le (sub hi)).2.1
    omega)

theorem stored_root {z : D1Access.Site Q M P W} (le : n ≤ Q)
    (sub : s ⊆ (tr.base n).state.hist.seen)
    (ok : D1Access.Stored tr e n x s z) (hi : i ∈ s) :
    ∃ cell, z.entry (e i) = some cell ∧ cell.frame.out.root = root tr e n i := by
  obtain ⟨cell,got,_,same,_,_⟩ := ok.localAt _ hi
  obtain ⟨b,o⟩ := D1Access.origin le (sub hi)
  refine ⟨cell,got,?_⟩
  rw [same.root,o.root,Address.birthHeader,root,at_birth tr o]
  exact congrArg (rename (Address.symbol tr.flags e))
    (D1Reset.OnTrace.actual tr x o.pub).output.root

end BeeKEMVariants.Dynamic.Space
