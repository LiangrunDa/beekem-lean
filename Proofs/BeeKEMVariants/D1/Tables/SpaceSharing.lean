module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceHot
public import Proofs.BeeKEMVariants.D1.Paths.AccessOrigin
public import Proofs.BeeKEMVariants.D1.Wire.WireBounds

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

theorem at_birth (o : D1Access.Origin tr n i q) : (tr.base n).book i = tr.frame q := by
  rw [← o.rank]
  exact Recover.frame_eq tr o.pub o.earlier o.le

theorem archived (early : j ≤ n) (le : n ≤ Q)
    (seen : i ∈ (tr.base j).state.hist.seen) : (tr.base n).book i = (tr.base j).book i := by
  obtain ⟨b,ok⟩ := D1Access.origin (early.trans le) seen
  rw [at_birth tr ok,← ok.rank]
  exact Recover.frame_eq tr ok.pub (ok.earlier.trans_le early) le

theorem shared (le : n ≤ Q) (seen : i ∈ (tr.base n).state.hist.seen)
    (inside : k ∈ parents ((tr.base n).book i).n) :
    ∃ j ∈ (tr.base n).state.hist.dag.atEvent i, k ∈ ((tr.base n).book j).dirty ∧
      ((tr.base n).book i).nodes k = ((tr.base n).book j).nodes k := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases yes : k ∈ ((tr.base n).book i).dirty
    · exact ⟨i,Finset.mem_insert_self ..,yes,rfl⟩
    obtain ⟨b,o⟩ := D1Access.origin le seen
    rw [at_birth tr o] at inside yes
    obtain ⟨u,old,same,lo,eq⟩ := Recover.clean_frame tr o.pub inside yes
    have prev := ih (i := u) b.val o.earlier b.isLt.le
    rw [← tr.old] at prev
    obtain ⟨v,mem,born,val⟩ := prev old lo
    have got : v ∈ (tr.base b.val).state.hist.seen := by
      rw [← tr.old]
      exact (tr.idx b).state.hist.sub _ (same.symm ▸ mem)
    have fixed := archived tr o.earlier.le le got
    rw [← tr.old] at fixed
    refine ⟨v,Finset.mem_insert_of_mem ?_,by rw [fixed]; exact born,?_⟩
    · rw [o.past,same]
      exact mem
    rw [at_birth tr o,fixed,eq,val]

theorem dirty_in (le : n ≤ Q) (seen : i ∈ (tr.base n).state.hist.seen) :
    ((tr.base n).book i).dirty ⊆ parents ((tr.base n).book i).n ∧
    0 < ((tr.base n).book i).n ∧ ((tr.base n).book i).n ≤ M ∧
    ((tr.base n).book i).dirty.card ≤ ((tr.base n).book i).n - 1 := by
  obtain ⟨b,o⟩ := D1Access.origin le seen
  have sz := Version.size ((tr.sound n le).cat _ seen)
  rw [at_birth tr o] at sz ⊢
  exact ⟨(D1Wire.frame_cost tr o.pub).1,tr.positive o.pub,sz,
    (D1Wire.frame_cost tr o.pub).2.1⟩

theorem born_node (le : n ≤ Q) (seen : i ∈ (tr.base n).state.hist.seen)
    (written : k ∈ ((tr.base n).book i).dirty) :
    ∃ q, Birth.lookup tr.flags i = some q ∧
      ((tr.base n).book i).nodes k = .fork (names M q k)
        (((tr.base n).book i).nodes (2*k)) (((tr.base n).book i).nodes (2*k+1)) := by
  obtain ⟨q,o⟩ := D1Access.origin le seen
  rw [at_birth tr o] at written ⊢
  have d := (D1Reset.OnTrace.actual tr tr.anchor o.pub).output
  exact ⟨q,o.born,(d.stored _ _ ((d.written _).mpr ⟨written,rfl⟩)).2⟩

end BeeKEMVariants.Dynamic.Space
