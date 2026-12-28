module

public import Proofs.BeeKEMVariants.D1.Paths.AccessBuild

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

theorem prior_records (sched : Schedule tr x order (q.val+1)) (k : ℕ) :
    let e := allocation tr x order (q.val+1) q.pos
    Stored tr e (q.val+1) x ((tr.base q.val).state.hist.inbox x)
      (online tr x order q.val q.pos k).records := by
  intro e
  have prior : Schedule tr x order q.val := fun b lt ↦ sched b (lt.trans q.val.lt_succ_self)
  have frozen := state_eq q.isLt.le prior k
    (fun j hj ↦ stable q.isLt sched q.pos q.val.le_succ hj)
  have unique := distinct_before tr (q := q) (distinct q.isLt sched q.pos)
  have earlier := running q.isLt.le unique (allocation_zero tr x order (q.val+1) q.pos) prior
  rw [online,← frozen]
  exact Stored.later (q := q) earlier ((tr.base q.val).state.hist.sub x)

end BeeKEMVariants.Dynamic.D1Access
