module

public import Proofs.BeeKEMVariants.D1.Paths.AccessSpace

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

theorem Origin.support (ok : Origin tr n i q)
    (here : i ∈ (tr.base n).state.hist.inbox x)
    (agree : ∀ j ∈ (tr.base n).state.hist.inbox x, e j = f j) :
    instruction tr e q ((tr.base n).state.hist.event i) =
      instruction tr f q ((tr.base n).state.hist.event i) := by
  let a := (tr.base n).state.hist.event i
  let g := (tr.idx q).state.hist
  let inp := Address.args tr q a
  have prior : g.inbox a.author ⊆ (tr.base n).state.hist.inbox x := by
    have sub := (tr.base n).state.hist.localClosed x i here
    rw [ok.past] at sub
    exact sub
  have sub : post g a ⊆ (tr.base n).state.hist.inbox x := by
    rw [post,DAG.atEvent,History.publish_past]
    exact Finset.insert_subset (ok.rank.symm ▸ here) prior
  have good : inp.good g a (D1Reset.OnTrace.cached tr q) := D1Reset.reference_good ..
  dsimp only [instruction]
  cases src : (Address.args tr q ((tr.base n).state.hist.event i)).source with
  | none =>
    change inp.source = none at src
    rw [D1Reset.Input.good,src] at good
    obtain ⟨_,eq,_⟩ := good
    apply congrArg Operation.first
    apply List.map_congr_left
    intro j mem
    have hit : j ∈ roster (g.publish a) (post g a) := by
      rw [← (listAt_spec _).2,← eq]
      exact List.mem_toFinset.mpr mem
    exact congrArg Fin.val (agree _ (sub (Finset.mem_filter.mp hit).1))
  | some j =>
    change inp.source = some j at src
    rw [D1Reset.Input.good,src] at good
    obtain ⟨_,eq⟩ := good
    have earlier : j ∈ g.inbox a.author := by
      rw [eq]
      exact Finset.mem_insert_self ..
    dsimp only
    rw [agree _ (prior earlier)]

theorem item_support (le : n ≤ Q) (here : i ∈ (tr.base n).state.hist.inbox x)
    (agree : ∀ j ∈ (tr.base n).state.hist.inbox x, e j = f j) :
    item tr e n i = item tr f n i := by
  obtain ⟨b,ok⟩ := origin (tr := tr) le ((tr.base n).state.hist.sub x here)
  rw [ok.item,ok.item,agree i here,ok.support here agree]

theorem own_here (mine : ((tr.idx q).event (tr.cmd q)).bind Event.row = some x) :
    (tr.idx q).state.hist.rank ∈ (tr.base (q.val+1)).state.hist.inbox x := by
  obtain ⟨a,pub,row⟩ := Option.bind_eq_some_iff.mp mine
  rw [tr.ending,Trace.after,(Stage.Index.send q pub).1]
  let g := (tr.idx q).state.hist
  have hit : g.rank ∈ rows (g.publish a).event ((g.publish a).inbox x) x := by
    rw [History.publish_rows,ite_eq_left row]
    exact Finset.mem_insert_self ..
  exact (Finset.mem_filter.mp hit).1

end BeeKEMVariants.Dynamic.D1Access
