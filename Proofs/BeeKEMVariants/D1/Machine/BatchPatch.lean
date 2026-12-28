module

public import Proofs.BeeKEMVariants.D1.Machine.Batch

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

def record (data : Info) (o : ℕ) :=
  data.getD o (false,Sensor.empty,Sensor.empty)

def child (lane : Word) (p : Sensor.Link) : Word :=
  if p.2 = 0 then D1Exec.off
  else D1Exec.on (D1Exec.publicKey (get (left lane) (p.2-1)))

def session (M o : ℕ) := if o = 0 then false else decide (o = M)

def component (C : Local) (z M j : ℕ) (lane : Word) (data : Info) (o : ℕ) :=
  let i := j*(M+1)+o
  let r := record data o
  D1Exec.packet C z (session M o) (child lane r.2.1) (child lane r.2.2)
    (get (left lane) i) (get (right lane) i).length

def part (C : Local) (z M j : ℕ) (lane : Word) (data : Info) (n : ℕ) :=
  encList encBits (((List.range n).filter fun o ↦ (record data o).1).reverse.map
    fun o ↦ D1Port.item o (component C z M j lane data o))

def patch (C : Local) (z M j : ℕ) (lane : Word) (data : Info) :=
  part C z M j lane data (M+1)

section Time
variable {m j n t o : X → ℕ} {lane : X → Word} {data : X → Info} {p : X → Sensor.Link}

theorem record_time (hd : ComputableInPolyTime data e infoEncoding)
    (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x ↦ record (data x) (o x)) e slotEncoding :=
  listGetDWithInput hd ho _

theorem child_time (hd : ComputableInPolyTime lane e encBits)
    (hp : ComputableInPolyTime p e Sensor.linkEncoding) :
    ComputableInPolyTime (fun x ↦ child (lane x) (p x)) e encBits :=
  (hp.snd'.decide_eq' (.const 0)).ite_decide (.const D1Exec.off)
    (pair_time (.const [true]) (D1Exec.publicKey_time
      (get_time (left_time hd) (unary_sub' hp.snd' (.const 1)))))

theorem session_time (hm : ComputableInPolyTime m e encUnary)
    (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x ↦ session (m x) (o x)) e encBool :=
  (ho.decide_eq' (.const 0)).ite_decide (.const false) (ho.decide_eq' hm)

theorem component_time (tc : LocalTime C) (hz : ComputableInPolyTime t e encUnary)
    (hm : ComputableInPolyTime m e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hv : ComputableInPolyTime lane e encBits) (hd : ComputableInPolyTime data e infoEncoding)
    (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x ↦ component C (t x) (m x) (j x) (lane x) (data x) (o x))
      e encBits := by
  have index := unary_add' (unary_mul' hj (unary_add' hm (.const 1))) ho
  have r := record_time hd ho
  exact D1Exec.packet_time tc hz (session_time hm ho)
    (child_time hv r.snd'.fst') (child_time hv r.snd'.snd')
    (get_time (left_time hv) index) (length_bits.comp (get_time (right_time hv) index))

theorem part_time (tc : LocalTime C) (hz : ComputableInPolyTime t e encUnary)
    (hm : ComputableInPolyTime m e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hv : ComputableInPolyTime lane e encBits) (hd : ComputableInPolyTime data e infoEncoding)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x ↦ part C (t x) (m x) (j x) (lane x) (data x) (n x))
      e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have b := ComputableInPolyTime.snd e encUnary
  have enabled := (record_time (hd.comp a) b).fst'
  have ids := (listReverse encUnary).comp (filterWith enabled id' (unary_range' hn))
  have v := D1Port.item_time b (component_time tc (hz.comp a) (hm.comp a) (hj.comp a)
    (hv.comp a) (hd.comp a) b)
  exact (mapWith v id' ids).of_enc_eq fun _ ↦ rfl

theorem patch_time (tc : LocalTime C) (hz : ComputableInPolyTime t e encUnary)
    (hm : ComputableInPolyTime m e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hv : ComputableInPolyTime lane e encBits) (hd : ComputableInPolyTime data e infoEncoding) :
    ComputableInPolyTime (fun x ↦ patch C (t x) (m x) (j x) (lane x) (data x)) e encBits :=
  part_time tc hz hm hj hv hd (unary_add' hm (.const 1))

end Time

section Semantics

theorem child_eq (d : Replay.Env B (MaterialAt P bits z)) (a : Replay.Child B) :
    child (D1Exec.laneCode S W z d) (Loop.link a) =
      D1Exec.childKey W z (fun b ↦ (d b).1.pair.1) a := by
  cases a with
  | skip => rfl
  | leaf b | fork b =>
    simp only [child,Loop.link,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      D1Exec.laneCode,D1Exec.workCode,left_pair,get_arr,D1Exec.publicKey_eq,D1Exec.childKey]

theorem session_eq (q : Fin Q) (o : Fin (M+1)) :
    session M o.val = D1Exec.isSession (Birth.role (slot q o)) := by
  rw [Birth.role,Birth.slot_val,Nat.mul_add_mod_of_lt o.isLt]
  unfold session D1Exec.isSession
  split_ifs <;> simp_all

theorem component_eq (hc : ShareCorrect S W C)
    (d : Replay.Env (Q*(M+1)) (MaterialAt P bits z))
    (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) (o : Fin (M+1)) :
    component C z M q.val (D1Exec.laneCode S W z d) (info c q u) o.val =
      D1Exec.packetCode W z (Stage.fragment (primitive S z) d c q u o) := by
  dsimp only [component,record]
  rw [← Birth.slot_val q o,info_get,session_eq q o]
  dsimp only
  rw [child_eq,child_eq]
  simp only [D1Exec.laneCode,D1Exec.workCode,left_pair,right_pair,get_arr,TreeStack.size_unary]
  exact D1Exec.packet_eq hc (Birth.role (slot q o)) (Stage.linkAt c q u o)
    (fun b ↦ (d b).1.pair.1) (d (slot q o)).1 (d (slot q o)).2

theorem part_succ (C : Local) (z M j : ℕ) (lane : Word) (data : Info) (n : ℕ) :
    part C z M j lane data (n+1) = D1Port.includeWord (record data n).1 n
      (component C z M j lane data n) (part C z M j lane data n) := by
  cases h : (record data n).1 <;>
    simp [part,List.range_succ,List.filter_append,h,D1Port.includeWord,D1Port.pushItem,
      encList_cons,encList_nil]

theorem part_eq (hc : ShareCorrect S W C)
    (d : Replay.Env (Q*(M+1)) (MaterialAt P bits z))
    (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M)
    (n : ℕ) (hn : n ≤ M+1) :
    part C z M q.val (D1Exec.laneCode S W z d) (info c q u) n =
      D1Port.patchCode W z (Stage.assemble (primitive S z) d c q u n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let o : Fin (M+1) := ⟨n,hn⟩
    rw [part_succ,ih (by omega),Stage.assemble,dite_eq_left (show n < M+1 from hn)]
    dsimp only [record]
    rw [info_get c q u o,component_eq hc d c q u o]
    unfold D1Port.includeWord Stage.insertFragment
    split
    · exact D1Port.patch_cons W z _ _ _
    · rfl

theorem patch_eq (hc : ShareCorrect S W C)
    (d : Replay.Env (Q*(M+1)) (MaterialAt P bits z))
    (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) :
    patch C z M q.val (D1Exec.laneCode S W z d) (info c q u) =
      D1Port.patchCode W z (Stage.message (primitive S z) d c q u) :=
  part_eq hc d c q u _ le_rfl

theorem trace_eq {A : Type} (hc : ShareCorrect S W C)
    (tr : D1Port.World P bits z Q M A) (hπ : tr.π = primitive S z) (q : Fin Q) :
    patch C z M q.val (D1Exec.laneCode S W z tr.lane) (info (tr.idx q) q (tr.cmd q)) =
      D1Port.patchCode W z (tr.patch q) := by
  rw [tr.message_eq,hπ,patch_eq hc]

end Semantics

end BeeKEMVariants.Dynamic.D1Batch
