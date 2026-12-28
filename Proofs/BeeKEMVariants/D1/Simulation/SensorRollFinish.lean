module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorRoll

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Roll

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Fields (readBit readBit_ofFn bitTab bitTab_value allBelow allBelow_iff)

open Proofs.BeeKEM.Variants.C1

open Stage (Trace)

theorem addresses_count (M now k : ℕ) (core decision sent : Word) :
    (addresses M now k core decision sent).length ≤ k := by
  rw [addresses,List.length_map,D1Logic.exposeList]
  split
  · rw [D1Logic.held,List.length_take]
    exact min_le_left ..
  exact Nat.zero_le _

theorem list_size {B : ℕ} (v : List (Fin B)) :
    (encList encUnary (v.map Fin.val)).length ≤ v.length * (2*B+1) := by
  induction v with
  | nil => simp [encList_nil]
  | cons j v ih =>
    rw [List.map_cons,encList_cons,List.length_append,length_delimit,encUnary_apply,
      List.length_replicate,List.length_cons,Nat.succ_mul v.length (2*B+1)]
    omega

theorem addresses_size {M Q : ℕ} (idx : Stage.Index Q M) (cmd : Stage.Command M) (q : Fin Q)
    (k : ℕ) (bound : idx.state.hist.rank ≤ Q+2) :
    (encList encUnary (addresses M q.val k (D1Logic.code Q idx.state.owner idx.state.hist)
      (D1Port.decisionCode (idx.plan cmd)) (D1Logic.Lookup.table idx.sent))).length ≤
      k * (2*(Q*(M+1))+1) := by
  have count := addresses_count M q.val k (D1Logic.code Q idx.state.owner idx.state.hist)
    (D1Port.decisionCode (idx.plan cmd)) (D1Logic.Lookup.table idx.sent)
  rw [addresses_eq idx cmd q k bound,List.length_map] at count
  rw [addresses_eq idx cmd q k bound]
  exact (list_size _).trans (Nat.mul_le_mul_right _ count)

variable {M Q : ℕ} {P S W A : Type}

def sessionAt (M i : ℕ) : Bool :=
  if i % (M+1) = 0 then false else decide (i % (M+1) = M)

@[fun_prop] theorem sessionAt_time {X : Type} {e : X ↪ Word} {m i : X → ℕ}
    (hm : ComputableInPolyTime m e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ sessionAt (m x) (i x)) e encBool := by
  have pos := unary_mod' hi (unary_add' hm (.const 1))
  exact (pos.decide_eq' (.const 0)).ite_decide (.const false) (pos.decide_eq' hm)

theorem sessionAt_eq (a : Birth.Addr Q M) :
    sessionAt M a.val = D1Exec.isSession (Birth.role a) := by
  unfold sessionAt D1Exec.isSession Birth.role
  split_ifs <;> simp_all

variable (tr : Trace Q M P S W A) (j : Fin Q)

theorem induction_eq (s : ℕ → State) (init : s 0 = initial (Q*(M+1)))
    (next : ∀ q : Fin Q, s (q.val+1) = update M Q j.val q.val tr.k
      (D1Logic.code Q (tr.idx q).state.owner (tr.idx q).state.hist)
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)))
      (D1Logic.Lookup.table (tr.idx q).sent) (s q.val))
    (n : ℕ) (le : n ≤ Q) : s n = report tr j n := by
  induction n with
  | zero => exact init.trans (initial_eq tr j)
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    rw [show n+1 = q.val+1 from rfl,next q]
    have old : s q.val = report tr j q.val := ih (Nat.le_of_succ_le le)
    rw [old,update_eq tr j q]

theorem update_from_ledger (tr : Trace Q (M+1) P S W A) (j q : Fin Q) :
    update (M+1) Q j.val q.val tr.k
      (Fields.left (D1Logic.encode Q (tr.idx q).state))
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)))
      (D1Logic.Lookup.table (tr.idx q).sent) (report tr j q.val) =
      report tr j (q.val+1) := by
  rw [D1Logic.core_encode,update_eq]

end BeeKEMVariants.Dynamic.Embedding.Sensor.Roll
