module

public import Proofs.BeeKEMVariants.D1.Stage.Credit

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

def marks (s : Index Q M) (q : Fin Q) (u : Command M) (b : Addr Q M) :=
  match s.plan u with
  | .ask how j => how && decide (b = sessionOf s q j)
  | _ => false

open Controller Replay Vault

variable {P S W A : Type}
namespace Trace
variable (z : Trace Q M P S W A)

theorem mark_put (b : Addr Q M) (q : Fin Q) :
    flag (z.deposited q) b true = flag (z.step q.val).value.cells b true := by
  rw [Bool.eq_iff_iff,flag_iff,flag_iff]
  unfold deposited
  rw [(z.same q).2.2.1]
  exact ⟨fun h ↦ after_put h,fun h ↦ h.put ..⟩

theorem mark_step (b : Addr Q M) (q : Fin Q) :
    flag (z.step (q.val+1)).value.cells b true =
      (flag (z.step q.val).value.cells b true || marks (z.idx q) q (z.cmd q) b) := by
  rw [z.cells_at,← z.mark_put b q,marks,selectWord]
  cases h : (z.idx q).plan (z.cmd q) with
  | ask s j =>
    simp only [take,z.credit h]
    by_cases e : b = sessionOf (z.idx q) q j
    · subst b
      simp [flag,z.credit h]
    simp [flag,e]
  | _ => simp

end Trace

end BeeKEMVariants.Dynamic.Stage
