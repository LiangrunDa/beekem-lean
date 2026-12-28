module

public import Proofs.BeeKEMVariants.D1.Machine.Batch
public import Proofs.BeeKEMVariants.D1.Protocol.LogicBound

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Batch
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security
open PPT PPT.Frontier PPT.Frontier.Fields
open BeeKEMVariants.Dynamic.Embedding
open Birth (Addr slot)

variable {Q M B : ℕ} {X : Type} {e : X ↪ Word}

def infoBound (Q M : ℕ) := (M+1)*(6*(Q*(M+1))+27)

def edgesBound (B n : ℕ) := n*(6*B+21)

private theorem slot_width (p : Bool) (a b : Replay.Child B) :
    (slotEncoding (p,Loop.link a,Loop.link b)).length ≤ 3*B+13 := by
  cases a <;> cases b <;>
    simp only [slotEncoding,Sensor.edgeEncoding,Sensor.linkEncoding,Loop.link,length_encProd,
      encBool_apply,List.length_cons,List.length_nil,TreeStack.size_unary] <;> omega

private theorem edge_width (a b : Replay.Child B) :
    (Sensor.edgeEncoding (Loop.link a,Loop.link b)).length ≤ 3*B+10 := by
  have := slot_width false a b
  simp only [slotEncoding,length_encProd,encBool_apply,List.length_cons,List.length_nil] at this
  omega

private theorem list_limit {α : Type} (enc : α ↪ Word) (xs : List α) {n w : ℕ}
    (len : xs.length ≤ n) (bound : ∀ x ∈ xs, (enc x).length ≤ w) :
    (encList enc xs).length ≤ listBudget n w :=
  (length_encList_le enc xs bound).trans (Nat.mul_le_mul_right _ len)

theorem info_length (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) :
    (infoEncoding (info c q u)).length ≤ infoBound Q M := by
  rw [infoBound,show 6*(Q*(M+1))+27 = 2*(3*(Q*(M+1))+13)+1 by omega]
  apply list_limit slotEncoding _ (info_size c q u).le
  intro v hv
  obtain ⟨o,rfl⟩ := List.mem_ofFn.mp hv
  exact slot_width _ _ _

theorem edges_length (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) :
    (Sensor.edgesEncoding (edges (info c q u))).length ≤ edgesBound (Q*(M+1)) (M+1) := by
  rw [edgesBound,show 6*(Q*(M+1))+21 = 2*(3*(Q*(M+1))+10)+1 by omega]
  apply list_limit Sensor.edgeEncoding _ (edges_size c q u).le
  intro v hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  obtain ⟨o,rfl⟩ := List.mem_ofFn.mp hp
  exact edge_width _ _

theorem infoBound_time {q m : X → ℕ}
    (hq : ComputableInPolyTime q e encUnary) (hm : ComputableInPolyTime m e encUnary) :
    ComputableInPolyTime (fun x ↦ infoBound (q x) (m x)) e encUnary := by
  have k := unary_add' hm (.const 1)
  exact unary_mul' k (unary_add' (unary_mul' (.const 6) (unary_mul' hq k)) (.const 27))

theorem edgesBound_time {b n : X → ℕ}
    (hb : ComputableInPolyTime b e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x ↦ edgesBound (b x) (n x)) e encUnary :=
  unary_mul' hn (unary_add' (unary_mul' (.const 6) hb) (.const 21))

theorem graph_length {α : Type} (T : Replay.Tree B α) (d : Replay.Env B α) :
    (Sensor.edgesEncoding (Sensor.edges T d)).length ≤ edgesBound B B := by
  rw [edgesBound,show 6*B+21 = 2*(3*B+10)+1 by omega]
  apply list_limit Sensor.edgeEncoding _ List.length_ofFn.le
  intro v hv
  obtain ⟨o,rfl⟩ := List.mem_ofFn.mp hv
  exact edge_width _ _

section Prefix
variable {K S W A : Type} (tr : Stage.Trace Q M K S W A)

def priorEdges (n : ℕ) : Sensor.Edges := ((List.ofFn (row tr)).take n).flatten

theorem prior_zero : priorEdges tr 0 = [] := rfl

theorem prior_step (q : Fin Q) :
    priorEdges tr (q.val+1) =
      priorEdges tr q.val ++ edges (info (tr.idx q) q (tr.cmd q)) := by
  rw [priorEdges,priorEdges,List.take_add_one,List.flatten_append,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact q.isLt),List.getElem_ofFn]
  simp only [Option.toList_some,List.flatten_cons,List.flatten_nil,List.append_nil,row]

theorem prior_eq : priorEdges tr Q = Sensor.edges tr.graph tr.lane := by
  rw [priorEdges,List.take_of_length_le (by rw [List.length_ofFn]),edges_eq]

theorem prior_length (n : ℕ) :
    (Sensor.edgesEncoding (priorEdges tr n)).length ≤
      edgesBound (Q*(M+1)) (Q*(M+1)) := by
  have bound := graph_length tr.graph tr.lane
  rw [← edges_eq tr,← List.take_append_drop n (List.ofFn (row tr)),List.flatten_append,
    Sensor.edgesEncoding,encList_append,List.length_append] at bound
  exact (Nat.le_add_right _ _).trans bound

end Prefix

theorem append_time {prior : X → Sensor.Edges} {data : X → Info}
    (hp : ComputableInPolyTime prior e Sensor.edgesEncoding)
    (hd : ComputableInPolyTime data e infoEncoding) :
    ComputableInPolyTime (fun x ↦ prior x ++ edges (data x)) e Sensor.edgesEncoding :=
  listAppend' hp (edges_time hd)

end BeeKEMVariants.Dynamic.D1Batch
