module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookup
public import Proofs.BeeKEMVariants.D1.Stage.Mark
public import Proofs.BeeKEM.PPT.Scalar.Keys

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic.Lookup

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat} {q : Fin Q} {f : Fin Q → Bool}

open IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits : Nat → Nat} {B z : Nat}

def marks (M : Nat) (xs : Word) (now : Nat) (d : Word) (b : Nat) :=
  decide (kind d = 5) && decide (b = session M xs now (arg d))

theorem marks_value (idx : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M)
    (b : Birth.Addr Q M) :
    marks M (table idx.sent) q.val (D1Port.decisionCode (idx.plan u)) b.val =
      Stage.marks idx q u b := by
  rw [← decision_eq, Stage.marks]
  cases idx.plan u with
  | ask how i => cases how <;> simp [marks, decision, session_value, Fin.val_inj]
  | _ => simp [marks, decision, deny]

@[fun_prop] theorem marks_time {m : A → Nat} {xs : A → Word} {now : A → Nat} {d : A → Word} {b : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hd : ComputableInPolyTime d enc encBits)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun z ↦ marks (m z) (xs z) (now z) (d z) (b z)) enc encBool := by
  unfold marks
  fun_prop

theorem mark_step {X Y Z : Type} (tr : Stage.Trace Q M X Y Z A) (q : Fin Q)
    (b : Birth.Addr Q M) :
    Vault.flag (tr.step (q.val+1)).value.cells b true =
      (Vault.flag (tr.step q.val).value.cells b true ||
        marks M (table (tr.idx q).sent) q.val
          (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) b.val) := by
  rw [marks_value, tr.mark_step]

def material (lane : Word) (i : Nat) := Fields.get (left lane) i

theorem material_value (S : Setup P bits) (W : PPT.Wire P) (z : Nat)
    (d : Replay.Env B (Embedding.MaterialAt P bits z)) (i : Fin B) :
    material (D1Exec.laneCode S W z d) i.val = D1Exec.encode S W z (d i).1 := by
  rw [material, D1Exec.laneCode, left_pair, D1Exec.workCode, get_arr]

@[fun_prop] theorem material_time {lane : A → Word} {i : A → Nat}
    (hlane : ComputableInPolyTime lane enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z ↦ material (lane z) (i z)) enc encBits := by
  unfold material
  fun_prop

end Proofs.BeeKEM.Variants.C1.D1Logic.Lookup
