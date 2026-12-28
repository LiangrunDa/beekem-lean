module

public import Proofs.BeeKEMVariants.D1.Paths.AccessOrigin

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}

theorem Origin.reader (ok : Origin tr n i q) (stored : Stored tr e n x ids s)
    (unique : Address.Distinct e (insert i ids))
    (past : (tr.base n).state.hist.dag.past i ⊆ ids)
    (off : (Address.args tr q ((tr.base n).state.hist.event i)).source = none) :
    let a := (tr.base n).state.hist.event i
    let input := Address.args tr q a
    ∀ j ∈ input.births, (s.reader (e i) a (e j).val).1 = (input.read j).1 := by
  intro a input j member
  let g := (tr.idx q).state.hist
  have good : input.good g a (D1Reset.OnTrace.cached tr q) := D1Reset.reference_good ..
  change input.source = none at off
  rw [D1Reset.Input.good,off] at good
  obtain ⟨_,eq,ready⟩ := good
  have inside : j ∈ roster (g.publish a) (post g a) := by
    rw [← (listAt_spec _).2,← eq]
    exact List.mem_toFinset.mpr member
  have included := (Finset.mem_filter.mp inside).1
  have permitted := (g.publish a).dag.event_subset (g.publish a).closed
    (show g.rank ∈ (g.publish a).seen from Finset.mem_insert_self ..) included
  have author : (input.read j).1 = ((tr.base n).state.hist.event j).author := by
    rw [ok.ext.event j permitted,ready j inside]
  rw [author]
  by_cases same : j = i
  · subst j
    simp [Site.reader,a]
  have earlier : j ∈ ids := by
    apply past
    rw [ok.past]
    rw [post,DAG.atEvent,History.publish_past] at included
    exact (Finset.mem_insert.mp included).resolve_left (fun he ↦ same (he.trans ok.rank))
  have diff : (e j).val ≠ (e i).val := fun he ↦ same (unique _
    (Finset.mem_insert_of_mem earlier) _ (Finset.mem_insert_self ..) (Fin.ext he))
  obtain ⟨cell,got,_,_,_,owner⟩ := stored.localAt j earlier
  rw [Site.entry] at got
  simp [Site.reader,diff,got,owner]

theorem Origin.install (ok : Origin tr n i q) (stored : Stored tr e n x ids s)
    (unique : Address.Distinct e (insert i ids)) (zero : (e 0).val = 0)
    (past : (tr.base n).state.hist.dag.past i ⊆ ids) :
    Stored tr e n x (insert i ids) (s.applyOne x (D1Access.item tr e n i)) := by
  let a := (tr.base n).state.hist.event i
  rw [ok.item,instruction]
  dsimp only
  cases src : (Address.args tr q ((tr.base n).state.hist.event i)).source with
  | none =>
    obtain ⟨same,size,_⟩ := Address.actual_rebuild tr x ok.pub src zero
      (s.reader (e i) a) (ok.reader stored unique past src)
    rw [ok.rank,← ok.root x] at same size
    exact stored.apply unique _ rfl same size
  | some j =>
    have good : (Address.args tr q a).good (tr.idx q).state.hist a
        (D1Reset.OnTrace.cached tr q) := D1Reset.reference_good ..
    unfold a at good
    rw [D1Reset.Input.good,src] at good
    obtain ⟨seen,eq⟩ := good
    have earlier : j ∈ ids := by
      apply past
      rw [ok.past,eq]
      exact Finset.mem_insert_self ..
    obtain ⟨cell,found,_,prev,size,_⟩ := stored.localAt _ earlier
    rw [ok.earlier_header x seen] at prev size
    obtain ⟨same,count,_,_⟩ := Address.actual_hot tr x ok.pub src rfl prev size
    rw [ok.rank,← ok.root x] at same count
    refine stored.apply unique _ ?_ same count
    rw [Site.render,found]
    rfl

end BeeKEMVariants.Dynamic.D1Access
