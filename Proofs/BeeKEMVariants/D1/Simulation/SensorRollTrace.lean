module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorRollBase
public import Proofs.BeeKEMVariants.D1.Stage.Run

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Roll

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Fields (readBit readBit_ofFn bitTab bitTab_value allBelow allBelow_iff)

open Proofs.BeeKEM.Variants.C1

open Stage (Trace)
open Birth (session)

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A) (j : Fin Q)

def report (n : ℕ) : State :=
  (mask (if j.val < n then (tr.atEnd j).exposed else ∅),
    mask (tr.step n).exposed, if j.val < n then (tr.idx j).live (tr.cmd j) else false)

def locations (q : Fin Q) : List ℕ :=
  ((Stage.exposeList tr.k (tr.idx q) (tr.cmd q)).map
    (Stage.memberOf (tr.idx q) q)).map Fin.val

theorem initial_eq : initial (Q*(M+1)) = report tr j 0 := by
  simp [report,tr.start,initial,zero_eq]

theorem report_length (n : ℕ) : (encoding (report tr j n)).length = size (Q*(M+1)) := by
  simp only [encoding,report,mask,length_encProd,encBits_apply,List.length_ofFn,
    encBool_apply,List.length_cons,List.length_nil,size]
  omega

theorem exposed_eq (q : Fin Q) :
    (tr.step (q.val+1)).exposed = (tr.step q.val).exposed ∪
      Stage.exposures tr.k (tr.idx q) q (tr.cmd q) := by
  rw [tr.last]
  dsimp only
  rw [(tr.same q).2.2.2,Stage.settled_expose]
  rfl

theorem current_eq (q : Fin Q) :
    merge (Q*(M+1)) (mask (tr.step q.val).exposed) (locations tr q) =
      mask (tr.step (q.val+1)).exposed := by
  rw [locations,merge_eq,exposed_eq]
  rfl

theorem advance_eq (q : Fin Q) :
    advance (Q*(M+1)) j.val q.val (report tr j q.val)
      ((tr.idx q).live (tr.cmd q)) (locations tr q) =
      report tr j (q.val+1) := by
  simp only [advance,report,current_eq]
  by_cases same : q = j
  · subst q
    simp only [↓reduceIte,Nat.lt_succ_self,(tr.same j).2.2.2,copy_eq]
  have other : q.val ≠ j.val := fun h ↦ same (Fin.ext h)
  have before : j.val < q.val+1 ↔ j.val < q.val := by omega
  simp only [other,↓reduceIte,before,copy_eq]

def sessionId (M j : ℕ) := j*(M+1)+M

theorem sessionId_eq (M : ℕ) (j : Fin Q) : sessionId M j.val = (session M j).val := by
  rw [sessionId,Birth.session,Birth.slot_val,Fin.val_last]

@[fun_prop] theorem sessionId_time {X : Type} {e : X ↪ Word} {m j : X → ℕ}
    (hm : ComputableInPolyTime m e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x ↦ sessionId (m x) (j x)) e encUnary :=
  unary_add' (unary_mul' hj (unary_add' hm (.const 1))) hm

theorem snapshot_eq :
    observation (Q*(M+1)) (sessionId M j.val) (edges tr.graph tr.lane) (report tr j Q)
      (tr.machine.accept (tr.step Q).value.app)
      (Vault.flag (tr.step Q).value.cells (session M j) true) =
    Sensor.snapshot tr.π tr.lane tr.machine tr.t tr.ideal (session M j) := by
  rw [sessionId_eq]
  simp only [observation,report,j.isLt,↓reduceIte]
  rfl

theorem assemble {es : Edges} {st : State} {accept marked : Bool}
    (hEdges : es = edges tr.graph tr.lane) (hst : st = report tr j Q)
    (ha : accept = tr.machine.accept (tr.step Q).value.app)
    (hm : marked = Vault.flag (tr.step Q).value.cells (session M j) true) :
    observation (Q*(M+1)) (sessionId M j.val) es st accept marked =
    Sensor.snapshot tr.π tr.lane tr.machine tr.t tr.ideal (session M j) := by
  rw [hEdges,hst,ha,hm,snapshot_eq]

end BeeKEMVariants.Dynamic.Embedding.Sensor.Roll
