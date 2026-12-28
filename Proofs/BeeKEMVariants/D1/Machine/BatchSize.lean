module

public import Proofs.BeeKEMVariants.D1.Machine.BatchPatch
public import Proofs.BeeKEMVariants.D1.Machine.BatchBound

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Batch
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret (Bits)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open BeeKEMVariants.Dynamic.Embedding
open Birth (Addr slot)

variable {Q M B z : ℕ} {X : Type} {e : X ↪ Word}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {C : Local}

variable {t : ℕ}

private theorem item_length (π : Controller.Primitive (P z).PK (P z).SK (Bits (bits z)))
    (d : Replay.Env (Q*(M+1)) (MaterialAt P bits z))
    (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) (o : Fin (M+1))
    (hu : M+1 ≤ t) (hw : bits z ≤ t) (hd : (D1Exec.laneCode S W z d).length ≤ t) :
    (D1Port.item o.val (D1Exec.packetCode W z (Stage.fragment π d c q u o))).length ≤
      D1Port.atomCap t := by
  have pkt : (D1Exec.packetCode W z (Stage.fragment π d c q u o)).length ≤
      (D1Exec.encode S W z (d (slot q o)).1).length + 3*bits z + 20 :=
    D1Port.packet_length S W π (Birth.role (slot q o)) (Stage.linkAt c q u o)
      (fun i ↦ (d i).1.pair.1) (d (slot q o)).1 (d (slot q o)).2
  rw [D1Exec.laneCode,TreeStack.size_pair,D1Exec.workCode] at hd
  have elt := MessageSize.field (fun i ↦ D1Exec.encode S W z (d i).1) (slot q o)
  rw [D1Port.item,TreeStack.size_pair,unaryWord_length,D1Port.atomCap]
  omega

theorem assemble_length (π : Controller.Primitive (P z).PK (P z).SK (Bits (bits z)))
    (d : Replay.Env (Q*(M+1)) (MaterialAt P bits z))
    (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M)
    (hu : M+1 ≤ t) (hw : bits z ≤ t) (hd : (D1Exec.laneCode S W z d).length ≤ t)
    (n : ℕ) (hn : n ≤ M+1) :
    (D1Port.patchCode W z (Stage.assemble π d c q u n)).length ≤
      listBudget n (D1Port.atomCap t) := by
  induction n with
  | zero => simp [Stage.assemble,D1Port.patchCode,listBudget]
  | succ n ih =>
    have prior := ih (by omega)
    let o : Fin (M+1) := ⟨n,hn⟩
    have one := item_length π d c q u o hu hw hd
    rw [Stage.assemble,dite_eq_left (show n < M+1 from hn),Stage.insertFragment]
    unfold listBudget at prior ⊢
    rw [Nat.succ_mul n]
    split
    · rw [← D1Port.patch_cons,D1Port.pushItem,List.length_append,encList_cons,encList_nil,
        List.append_nil,length_delimit,encBits_apply]
      exact (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 one) 1)
        prior).trans_eq (Nat.add_comm _ _)
    exact prior.trans (Nat.le_add_right _ _)

theorem message_length (π : Controller.Primitive (P z).PK (P z).SK (Bits (bits z)))
    (d : Replay.Env (Q*(M+1)) (MaterialAt P bits z))
    (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M)
    (hu : M+1 ≤ t) (hw : bits z ≤ t) (hd : (D1Exec.laneCode S W z d).length ≤ t) :
    (D1Port.patchCode W z (Stage.message π d c q u)).length ≤ D1Port.listCap t :=
  (assemble_length π d c q u hu hw hd (M+1) le_rfl).trans (Nat.mul_le_mul_right _ hu)

theorem patch_length (hc : ShareCorrect S W C)
    (d : Replay.Env (Q*(M+1)) (MaterialAt P bits z))
    (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M)
    (hu : M+1 ≤ t) (hw : bits z ≤ t) (hd : (D1Exec.laneCode S W z d).length ≤ t) :
    (patch C z M q.val (D1Exec.laneCode S W z d) (info c q u)).length ≤ D1Port.listCap t := by
  rw [patch_eq hc]
  exact message_length _ d c q u hu hw hd

def produce (C : Local) (z M j : ℕ) (lane : Word) (data : Info) (prior : Sensor.Edges) :=
  (patch C z M j lane data,prior ++ edges data)

def outputEncoding := encProd encBits Sensor.edgesEncoding

def outputBound (B t : ℕ) := pairBudget (D1Port.listCap t) (edgesBound B B)

theorem produce_time {m j t : X → ℕ} {lane : X → Word}
    {data : X → Info} {prior : X → Sensor.Edges} (tc : LocalTime C)
    (hz : ComputableInPolyTime t e encUnary)
    (hm : ComputableInPolyTime m e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hv : ComputableInPolyTime lane e encBits) (hd : ComputableInPolyTime data e infoEncoding)
    (hp : ComputableInPolyTime prior e Sensor.edgesEncoding) :
    ComputableInPolyTime
      (fun x ↦ produce C (t x) (m x) (j x) (lane x) (data x) (prior x)) e outputEncoding :=
  (patch_time tc hz hm hj hv hd).prod (append_time hp hd)

theorem outputBound_time {b t : X → ℕ}
    (hb : ComputableInPolyTime b e encUnary) (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x ↦ outputBound (b x) (t x)) e encUnary := by
  have a := unary_mul' (.const 40) (unary_add' ht (.const 1))
  have l := unary_mul' ht (unary_add' (unary_mul' (.const 2) a) (.const 1))
  exact unary_add' (unary_add' (unary_mul' (.const 2) l) (.const 1)) (edgesBound_time hb hb)

variable {A : Type} {tr : D1Port.World P bits z Q M A}

theorem produce_eq (hc : ShareCorrect S W C)
    (tr : D1Port.World P bits z Q M A) (hπ : tr.π = primitive S z) (q : Fin Q) :
    produce C z M q.val (D1Exec.laneCode S W z tr.lane) (info (tr.idx q) q (tr.cmd q))
      (priorEdges tr q.val) =
      (D1Port.patchCode W z (tr.patch q),priorEdges tr (q.val+1)) := by
  rw [produce,trace_eq hc tr hπ,prior_step]

theorem trace_length (ok : D1Port.Budget S W z t tr) (q : Fin Q) :
    (outputEncoding (D1Port.patchCode W z (tr.patch q),priorEdges tr (q.val+1))).length ≤
      outputBound (Q*(M+1)) t := by
  have one := message_length tr.π tr.lane (tr.idx q) q (tr.cmd q)
    ok.users ok.width ok.data
  rw [← tr.message_eq] at one
  rw [outputEncoding,length_encProd,encBits_apply]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 one) 1)
    (prior_length tr _)

theorem produce_length (hc : ShareCorrect S W C)
    (ok : D1Port.Budget S W z t tr) (hπ : tr.π = primitive S z) (q : Fin Q) :
    (outputEncoding (produce C z M q.val (D1Exec.laneCode S W z tr.lane)
      (info (tr.idx q) q (tr.cmd q)) (priorEdges tr q.val))).length ≤ outputBound (Q*(M+1)) t := by
  rw [produce_eq hc tr hπ]
  exact trace_length ok q

end BeeKEMVariants.Dynamic.D1Batch
