module

public import Proofs.BeeKEM.Security.PhaseLearningSteady
public import Proofs.BeeKEM.Security.PhaseLearningTeachCells

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide Wide.Select Wide.Select.Common
open Pack.Feature (Cell)

variable {m q B W : Nat} {t v : Transcript (User m)}

namespace Steady

variable (h : Steady q t v) (C : Teach.Plan m q B W)
include h

theorem required (c : Cell m q W) : C.required t c = C.required v c := by
  rcases c with b | ⟨s,w⟩
  · rw [Teach.Plan.required,Teach.Plan.required,h.least_eq]
  rw [Teach.Plan.required,Teach.Plan.required,← h.least_eq]
  cases on : (least q t).row s with
  | false => rfl
  | true => rw [h.through_of_mark on]

theorem mark (keep : C.keep t = C.keep v) (group : C.group t = C.group v)
    (i : Fin B) (c : Cell m q W) : C.mark t i c = C.mark v i c := by
  rw [Teach.Plan.mark,Teach.Plan.mark,keep,group,h.required]

theorem report (keep : C.keep t = C.keep v) (group : C.group t = C.group v)
    (a : Fin B × Cell m q W) : C.report t a ↔ C.report v a := by
  rw [Teach.Plan.report,Teach.Plan.report,h.mark C keep group]

theorem supplies {keys : Teach.KeysUsed m q B W} (listed : Teach.Plan.Listed keys C t)
    (keep : C.keep t = true) : C.Supplies keys t v (C.group t) :=
  Teach.Plan.supplies_of_prefix listed keep h.least_eq fun _ hit ↦
    (h.symm.through_of_mark hit).symm

end Steady

end Proofs.BeeKEM.Security.Live.Phase.Learning
