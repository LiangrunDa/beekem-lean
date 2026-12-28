module

public import Proofs.BeeKEMVariants.D1.Index.RangeProgram

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Program

namespace Expr

def steps (s : Index) (x : Nat) {α : Kind} : Expr α → Nat
  | .zero | .one | .countReg | .headReg | .offReg | .arg | .yes | .no => 1
  | .half a => steps s x a + 1
  | .pow a => steps s x a + 2
  | .peek _ a => steps s x a + 6
  | .op _ a b => steps s x a + steps s x b + 3
  | .branch c a b => steps s x c + 1 +
      (if eval s x c then steps s x a else steps s x b)

theorem steps_le (s : Index) (x : Nat) {α : Kind} (e : Expr α) : steps s x e ≤ work e := by
  induction e <;> simp only [steps, work]
  all_goals first | omega | split <;> omega

end Expr

open Expr

def Write.steps (s : Index) (x : Nat) (w : Write) : Nat :=
  w.enable.steps s x + 1 +
    (if eval s x w.enable then w.addr.steps s x + w.value.steps s x + 6 else 0)

theorem Write.steps_le (s : Index) (x : Nat) (w : Write) :
    w.steps s x ≤ w.work := by
  have := w.enable.steps_le s x
  have := w.addr.steps_le s x
  have := w.value.steps_le s x
  unfold steps work
  split <;> omega

def Batch.steps (s : Index) (x : Nat) (a : Batch) : Nat :=
  a.n.steps s x + a.b.steps s x + a.r.steps s x +
    a.logs.steps s x + a.owner.steps s x + a.starts.steps s x + a.masks.steps s x +
    a.mins.steps s x + a.prev.steps s x + a.last.steps s x + 39

theorem Batch.steps_le (s : Index) (x : Nat) (a : Batch) : a.steps s x ≤ a.work := by
  have := a.n.steps_le s x
  have := a.b.steps_le s x
  have := a.r.steps_le s x
  have := a.logs.steps_le s x
  have := a.owner.steps_le s x
  have := a.starts.steps_le s x
  have := a.masks.steps_le s x
  have := a.mins.steps_le s x
  have := a.prev.steps_le s x
  have := a.last.steps_le s x
  unfold steps work
  omega

theorem append_cost (s : Index) (x : Nat) : append.steps s x ≤ 478 :=
  (append.steps_le s x).trans_eq append_work

theorem probe_cost (s : Index) (t : Nat) : probe.steps s t ≤ 322 :=
  (probe.steps_le s t).trans_eq probe_work

end Proofs.BeeKEM.Variants.C1.Range.Program
